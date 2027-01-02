"""Print the integer rules as Lean data. No identities are inserted by this program."""
from pathlib import Path
src=Path(__file__).parent
records=[tuple(map(int,l.split())) for l in (src/'rule.txt').read_text().splitlines()]
assert len(records)==294
head="""import RuleData
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
namespace GridRule
"""
def table(m,name):
 r=[(x,w) for n,x,w in records if n==m]
 assert len(r)==m
 return f'def {name} : Nodes := [\n'+',\n'.join(f'  ({x}, {w})' for x,w in r)+']\n'
head+="""
theorem combine {a b : List Nat} {p : Nat → Bool}
    (h : a.all p = true) (g : b.all p = true) : (a ++ b).all p = true := by
  simp [List.all_append, h, g]

"""
(src/'RuleNodes.lean').write_text(head+table(80,'innerRule')+table(214,'outerRule')+'end GridRule\n')
(src/'GridBatch').mkdir(exist_ok=True)
imports=''
def verify(name,d,step):
 global imports
 proofs=[]
 for j in range(0,d+1,step):
    ns=list(range(j,min(d+1,j+step)))
    t=f'{name}_m{j:03d}'
    subproofs=[]
    s='import RuleNodes\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 8192\nnamespace GridRule\n'
    for k in range(0,len(ns),4):
        u=f'{t}_b{k:02d}'
        s+=f'private theorem {u} : ({ns[k:k+4]} : List Nat).all (check {name}) = true := by decide +kernel\n'
        subproofs.append(u)
    s+=f'theorem {t} : ({ns} : List Nat).all (check {name}) = true :=\n  {join(subproofs)}\nend GridRule\n'
    (src/'GridBatch'/f'{t}.lean').write_text(s)
    imports+=f'import GridBatch.{t}\n'
    proofs.append(t)
 return f"""
theorem {name}_checks : shape {name} = true ∧
    (List.range {d+1}).all (check {name}) = true :=
  by
    have H := {join(proofs)}
    refine ⟨by decide +kernel, ?_⟩
    exact pack H (by decide +kernel)
#print axioms {name}_checks
"""
def join(ts):
 while len(ts)>1:
    ts=[f'(combine {p} {ts[i+1]})' if i+1<len(ts) else p for i,p in enumerate(ts) if i%2==0]
 return ts[0]
proofs=verify('innerRule',159,48)+verify('outerRule',426,16)
(src/'Rules129.lean').write_text(imports+'set_option maxHeartbeats 6000000\nset_option maxRecDepth 8192\nnamespace GridRule\nprivate theorem pack {a b : List Nat} {p : Nat → Bool} (h : a.all p = true) (e : a = b) : b.all p = true := e ▸ h\n'+proofs+'end GridRule\n')
