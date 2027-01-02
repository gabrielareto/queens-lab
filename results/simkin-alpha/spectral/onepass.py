"""Check the same sources without loading the Mathlib imports twice."""
from pathlib import Path
import hashlib, os, re, subprocess, tempfile
os.chdir(Path(__file__).resolve().parent)
def read(name):
    text=Path(name+'.lean').read_text()
    print(name+'.lean', hashlib.sha256(text.encode()).hexdigest(), flush=True)
    return text.splitlines()
ref=read('SpectralATarget')
proof=read('SpectralA')
imports=sorted(set(l for l in ref+proof if l.startswith('import Mathlib')))
def sections(lines):
    chunks=[]
    for i,line in enumerate(lines):
        if line.startswith('/-! '):
            comment=i
        if line=='namespace SpectralA':
            p=comment if 'comment' in locals() else i
        elif line=='end SpectralA':
            chunks.append(lines[p:i+1])
            if 'comment' in locals():
                del comment
    return chunks
linear,outer=sections(ref)
step,budget,reserve,iterated,tests=sections(proof)
# Group definitions at their original positions. Both copies of the section
# header on the outer problem must agree before the contexts are joined.
i=outer.index('namespace SpectralA')
j=iterated.index('omit [NormedSpace ℝ E] in')
if outer[i:i+j]!=iterated[:j]:
    raise RuntimeError('section mismatch')
parts=[linear,step,budget,reserve,outer[:-1]+iterated[j:],tests]
joined=imports+sum([['']+block for block in parts],[])
merged='\n'.join(joined)+'\n'
def substantive(lines):
    return [l for l in lines if l and not l.startswith('import ')]
from collections import Counter
if Counter(substantive(ref+proof))!=Counter(substantive(joined+iterated[:j]+['end SpectralA'])):
    raise RuntimeError('unaccounted source line')
print('Merged.lean',hashlib.sha256(merged.encode()).hexdigest(),flush=True)
subprocess.run(['lean','--version'],check=True)
with tempfile.TemporaryDirectory(dir='.') as tmp:
    path=Path(tmp)/'Merged.lean'
    path.write_text(merged)
    r=subprocess.run(['lean','-j2',path.name],cwd=tmp,stdout=subprocess.PIPE,text=True)
    print(r.stdout,flush=True)
    r.check_returncode()
    allowed='depends on axioms: [propext, Classical.choice, Quot.sound]'
    if r.stdout.count(allowed)!=22 or r.stdout.count('depends on axioms:')!=22:
        raise RuntimeError('unexpected axiom report')
print('PASS. Combined sources checked. All 22 axiom reports match.')
