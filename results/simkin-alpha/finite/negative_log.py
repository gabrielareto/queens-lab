"""Check both good and perturbed local witnesses in Lean after replay_logs.sh."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from make_log import header, row, pack, coefficients, cert

root = Path(__file__).resolve().parent
s = header + cert(0,False) + cert(0,True) + cert(64,False)
# The aggregate axial price and both lengths survive these offsetting changes.
for i,delta in enumerate([10**14,-10**14]):
    a,v,d = row(i)
    c,r,k = coefficients(a,d)
    s += f'example : ¬ intOK {pack(c)} ({v+delta}) := by decide +kernel\n'
a,v,d = row(0)
c,r,k = coefficients(a,d)
s += f'example : ¬ sourceOK {a} {a} true := by decide +kernel\n'
r[0] += 1
s += f'example : ¬ derivOK {a} (makeG {a} {pack(c)} {d}) {pack(r)} := by decide +kernel\n'
a,v,d = row(64)
c,r,k = coefficients(a,d)
# Keep the diagonal coefficients and residual but omit the +P reconstruction.
s += f'example : ¬ derivOK {a} (makeG {a} {pack(c)} 0) {pack(r)} := by decide +kernel\n'
s += 'end PieceCert\n'
env = dict(os.environ,LEAN_PATH=str(root)+os.pathsep+os.environ.get('LEAN_PATH',''))
with TemporaryDirectory() as tmp:
    Path(tmp,'Guard.lean').write_text(s)
    subprocess.run(['lean','-j1','Guard.lean'], cwd=tmp, env=env, check=True)
print('3 valid local witnesses accepted. 5 specific corrupted checks rejected by the kernel.')
