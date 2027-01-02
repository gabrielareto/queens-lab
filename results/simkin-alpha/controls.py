"""Small exact regression tests for the native engine. Python standard library only."""
import subprocess,sys
from fractions import Fraction as Q
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent/'proof'))
from continua.verifica import defects,integral,uni
if not __debug__: raise RuntimeError("Enable assertions")
it=iter(subprocess.check_output(['./tests','dump'],text=True).splitlines())
count=0
for l in it:
 m,k,B,D=map(int,l.split())
 p=[list(map(int,next(it).split())) for _ in range(3*m)]
 E=Q(1<<70,1<<B)
 for f in (0,1):
  mean,sq=map(Q,next(it).split())
  c,d=defects(p,m,D,k,bool(f))
  u=sum(integral(r,d) for r in c)/len(c)
  v=sum(integral(uni(r,r),d*d) for r in c)/len(c)
  assert abs(u-mean)<=E and 0<=sq-v<=2*E
 count+=1
assert count==48
print("48 profiles checked against exact polynomial integration. All four moments agree within the error bounds.")
