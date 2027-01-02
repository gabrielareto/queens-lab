"""Translate the integer witness without evaluating any assertion externally."""
import hashlib
from pathlib import Path
src = Path(__file__).parent
path = src.parent/'data'/'alpha129.txt'
raw=path.read_bytes()
header,*lines=raw.decode('ascii').splitlines()
assert [int(a) for a in header.split()]==[2**320,64]
assert len(lines)==192 and all(len(r.split())==54 for r in lines)
assert all(' '.join(str(int(x)) for x in line.split())==line for line in lines)
def table(name,rows,lower):
    s=''.join(f'def {name}{i:03d} : List ℤ := ['+', '.join(row.split())+']\n' for i,row in enumerate(rows))
    s+=f'\ndef {name} : List (List ℤ) := [\n'
    s+=',\n'.join(f'  {name}{i:03d}' for i in range(len(rows)))
    return s+']\n\ntheorem '+name+'_bounds : '+name+'.length = '+str(len(rows))+' ∧\n    '+name+'.all (okRow '+str(lower)+') = true := by decide +kernel\n\n'
content = f'''import Factor

/- Generated with make_table.py. Integer witness SHA-256
{hashlib.sha256(raw).hexdigest()} -/
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace AlphaBoard

'''+table('axialData',lines[:64],16019)+table('slantData',lines[64:],1734)+'''end AlphaBoard
#print axioms AlphaBoard.axialData_bounds
#print axioms AlphaBoard.slantData_bounds
'''
(src/'Table129.lean').write_text(content)
