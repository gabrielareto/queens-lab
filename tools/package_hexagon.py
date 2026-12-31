"""Build the single-source upload and its local preview from the same bytes.

From the repository root run python3 tools/package_hexagon.py --paper bands --output /some/empty/dir
The chosen directory must have no existing output files. No network or upload.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
names = {'thresholds': ('queens-thresholds', 'thresholds'),
         'bands': ('queen-covers', 'queen-covers'),
         'signals': ('queen-information-r1', 'queen-information-r1'),
         'width': ('queens-width', 'queens-width')}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, required=True)
parser.add_argument('--paper', choices=names, default='thresholds')
args = parser.parse_args()
stem, pdfstem = names[args.paper]
source = root / 'results' / args.paper / (args.paper + '.tex')
day = {'thresholds': 26, 'signals': 30, 'width': 30}.get(args.paper, 29)
out = args.output.resolve()
out.mkdir(parents=True, exist_ok=True)
package = out / (stem + '-hexagon.zip')
preview = out / (pdfstem + '.pdf')
if package.exists() or preview.exists():
    raise SystemExit('Choose a directory with no prior package or preview.')

tex = source.read_bytes()
if re.search(rb'\\(input|include|includegraphics|write18|openout|usemintedstyle)\b', tex):
    raise SystemExit('Review external source dependencies first.')
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    files = {'main.tex': tex}
    if args.paper == 'width':
        for name in ['lean/Width11.lean', 'lean/lean-toolchain',
                     'check_width.py', 'check_parity.py']:
            path = source.parent / name
            files['anc/' + path.name] = path.read_bytes()
    with ZipFile(work / package.name, 'w') as archive:
        for name, data in files.items():
            entry = ZipInfo(name, date_time=(2026, 12, day, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(work / package.name) as archive:
        if archive.namelist() != list(files) or any(
                archive.read(name) != data for name, data in files.items()):
            raise SystemExit('Unexpected source archive.')
        if archive.testzip() is not None:
            raise SystemExit('Corrupt archive.')
        archive.extract('main.tex', work)
    # The source is extracted into a fresh directory, with no companion files.
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(1798243200 + 86400 * (day-26)), FORCE_SOURCE_DATE='1')
    for _ in range(3):
        build = subprocess.run(
            ['pdflatex', '-no-shell-escape', '-interaction=nonstopmode',
             '-halt-on-error', '-file-line-error', 'main.tex'],
            cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            timeout=120
        )
        if build.returncode:
            raise SystemExit(build.stdout.decode(errors='replace')[-1600:])
    log = (work / 'main.log').read_text(errors='replace')
    issues = [line for line in log.splitlines() if
              re.search(r'Warning:|Overfull|Missing character|^! ', line)]
    if issues:
        raise SystemExit('\n'.join(issues))
    print(next(line for line in log.splitlines() if 'Output written on' in line))
    pdf = (work / 'main.pdf').read_bytes()
    zipdata = (work / package.name).read_bytes()
    if len(zipdata) > 100*2**20 or len(zipdata) + sum(map(len, files.values())) > 250*2**20:
        raise SystemExit('Check current upload size limits.')
    for dest, data in [(package, zipdata), (preview, pdf)]:
        with dest.open('xb') as f:
            f.write(data)
        print(dest.name, len(data), 'bytes', hashlib.sha256(data).hexdigest())
    print('main.tex', len(tex), 'bytes', hashlib.sha256(tex).hexdigest())
