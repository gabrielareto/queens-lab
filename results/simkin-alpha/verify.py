"""Small offline audit of archived evidence. Does not redo the moment integrals."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import re,os
if not __debug__: raise SystemExit('enable assertions')
os.chdir(Path(__file__).resolve().parent)
def read(x):
    return Path('evidence',x).read_text()
def digest(x):
    return sha256(Path(x).read_bytes()).hexdigest()
for row in Path('SHA256SUMS').read_text().splitlines():
    sha,name=row.split('  ',1)
    assert digest(name)==sha,name
def val(s,k):
    return Q(next(t.split('=',1)[1] for t in s.splitlines() if t.startswith(k+'=')))
def exact(s):
    a,b=next(t.split()[2:] for t in s.splitlines() if t.startswith('rational endpoints '))
    return Q(a),Q(b)
def digit(u,d,rounded=False):
    return (u*10**(d-1)+Q(int(rounded),2))//1
def check(s,target):
    lo,hi=val(s,'lower'),val(s,'upper')
    a,b=exact(s)
    assert lo<=a<b<=hi and val(s,'width')==hi-lo<Q(1,10**target)
    return lo,hi,a,b
def parse(x):
    return dict(p.split('=',1) for p in x.split() if '=' in p)
cases={}
for k in ('75','106','r106','128','r128','f55','directed'):
    s=read(k+'.bounds')
    assert s.startswith('status=success\n')
    cases[k]=check(s,55 if k=='directed' else int(k.lstrip('rf')))
    run=read(k+'.run')
    assert run.rstrip().endswith('exit 0')
    trials=[parse(t) for t in run.splitlines() if t.startswith('  test=')]
    assert trials and all((Q(t['frozen_bound'])<=Q(t['mixed_limit']))==(t['accepted']=='1') for t in trials)
    if k.startswith('r'): assert all(t['test']=='richardson' for t in trials)
    if k=='f55':
        assert trials[0]['accepted']=='0' and trials[1]['test']=='richardson' and trials[1]['accepted']=='1'
    if k=='directed':
        checks=[parse(t) for t in run.splitlines() if 'steps_checked' in t]
        assert len(checks)==len(trials)>0
        for t,r in zip(trials,checks):
            assert t['test']=='directed' and t['inner']==r['steps_checked']
            assert Q(r['worst_perturbation'])<Q(r['perturbation_limit'])
failed=read('fail.run')
assert 'status=unmet' in failed and 'accepted=1' not in failed and failed.rstrip().endswith('exit 2')
legacy=read('legacy-full.txt')
assert digest('data/D.txt')==legacy.split()[3]
previous=exact(legacy)
U,V,a,b=cases['128']
pairs=[(l,h) for _,_,l,h in cases.values()]+[previous]
assert max(l for l,h in pairs)<min(h for l,h in pairs)
assert cases['106'][:2]==cases['r106'][:2]
assert cases['128'][:2]==cases['r128'][:2]
assert U<=previous[0]<previous[1]<=V
assert V-U==Q(145425,10**134)
assert Q('1.9440010223327')<U<V<Q('1.9440010262694')
assert Q('3.9367e-9')/(V-U)>270*10**118
D=digit(U,129)
for r in (False,True):
    assert digit(U,129,r)==digit(V,129,r)==D+int(r)
    assert digit(U,130,r)!=digit(V,130,r)
# Coarser interval passed to the conditional Lean certificate.
facts=read('facts.txt')
z=dict(x.split() for x in facts.splitlines() if len(x.split())==2)
assert int(z['D'])==D==int(re.search('def digits : ℕ := ([0-9]+)',Path('finite/Transport.lean').read_text())[1])
assert Q(z['dual_lower'])==a and Q(z['interval_upper'])==b
assert 0<=Q(z['U'])<=Q(99,10**132) and 0<=Q(z['V'])<=Q(5,10**138)
assert 0<=Q(z['e'])<=Q(1,10**68)
assert Q(z['a'])>=Q(77,1000) and Q(z['b'])>=Q(173,1000)
assert Q(1000*D+641,10**131)<=a<=Q(z['dual_upper'])<=Q(1000*D+643,10**131)
assert b<Q(1000*D+800,10**131)
# One deliberately damaged outward bound must fail even at the correct tolerance.
bad=read('128.bounds').replace('upper='+str(read('128.bounds').split('upper=')[1].splitlines()[0]),'upper=1.94')
try: check(bad,128)
except AssertionError: pass
else: raise AssertionError('bad endpoint accepted')
print('Recorded arithmetic and overlap passed. Conditional digits including units: 129.')
print('Truncated:',str(D)[0]+'.'+str(D)[1:])
print('Rounded:  ',str(D+1)[0]+'.'+str(D+1)[1:])

# The small exact-margin audit, without repeating the full integration.
from runpy import run_path
run_path(str(Path('finite/audit_grid.py').resolve()), run_name='__main__')
