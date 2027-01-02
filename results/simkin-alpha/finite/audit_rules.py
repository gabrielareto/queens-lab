"""Independent exact power-basis moment test for both full-degree rules."""
from pathlib import Path
if not __debug__:
    raise SystemExit("enable assertions")
S = 2**528
table = [tuple(map(int, row.split())) for row in
         (Path(__file__).parent/'rule.txt').read_text().splitlines()]
assert len(table) == 294
for m, d in ((80,159), (214,426)):
    nodes = [(x,w) for k,x,w in table if k==m]
    assert len(nodes)==m
    assert all(0<x<S and 0<w<S for x,w in nodes)
    assert sum(w for x,w in nodes) < 2*S
    numerators = [S]*m
    for j in range(d+1):
        a = sum(w*(v >> (j*528)) for (x,w),v in zip(nodes,numerators))
        assert abs(a*(j+1)-S*S) <= 256*S*(j+1), (m,j)
        numerators = [v*x for v,(x,w) in zip(numerators,nodes)]
    print(m,"nodes, all",d+1,"moments passed")
