"""Run the offline checks in dependency order. From anywhere, python3 /path/to/check.py [--full]."""
import argparse
from pathlib import Path
import subprocess
import sys
import re

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--full',action='store_true',help='also re-run all fixed-queen searches')
args = parser.parse_args()


def run(result,script='verify.py',extended=False):
    path = root/'results'/result/script
    command = [sys.executable,'-B',str(path)]
    if extended and args.full:
        command.append('--full')
    print(f'\n[{result}/{script}]', flush=True)
    subprocess.run(command,check=True,cwd=path.parent)


run('simkin-alpha')
run('placements')
run('coverage',extended=True)
run('frames')
run('thresholds',extended=True)
run('thresholds','check_transitions.py')
if args.full:
    run('thresholds','check_four_queens.py')
run('six-queens','check_witness.py')
run('six-queens',extended=True)
if args.full:
    run('six-queens','audit21.py')
run('vacancies',extended=True)
run('bands',extended=True)
run('signals')
run('odd-queens')
run('width','check_width.py')
run('width','check_parity.py')
for path in root.rglob('*.md'):
    for link in re.findall(r'\]\(([^ )]+)\)',path.read_text()):
        if link.startswith(('https://','http://','#')):
            continue
        target = (path.parent/link.split('#')[0]).resolve()
        if not target.is_relative_to(root) or not target.exists():
            raise ValueError(f'Bad local link in {path.name}: {link}')
print('\nAll selected checks passed, including local documentation links.')
