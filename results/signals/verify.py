"""Finite tests of the list inequalities and product reweighting with rational probabilities.
No fitting, entropy estimates or tests on growing queen boards. Standard library only.
"""
from fractions import Fraction as F
from itertools import product

def require(x):
    if not x:
        raise ValueError('failed rational check')

def list_check():
    # Two axes outcomes with different laws. Include ties and zero-mass atoms.
    weights=(F(2,5),F(3,5))
    laws=((F(1,2),F(1,4),F(1,4)),(F(0),F(1,2),F(1,2)))
    def mass(pair):
        return sum(w*sum(z for z, take in zip(row,L) if take)
                   for w,row,L in zip(weights,laws,pair))
    lists=list(product((0,1),repeat=3))
    tests=0
    for u in (F(0),F(1,5),F(1,4),F(2,5),F(1,2),F(1)):
        high=[[v>=u for v in row] for row in laws]
        rare=[[v>u for v in row] for row in laws]
        require(max(map(sum,high))*u<=1)
        require(1-mass(high)==mass([[v<u for v in row] for row in laws]))
        for pair in product(lists,repeat=2):
            require(mass(pair)<=mass(rare)+max(map(sum,pair))*u)
            tests+=1
    # At the last threshold no symbol reaches mass one.
    require(sum(high[0])==0)
    return tests

def reweight():
    # Generic auxiliary weights. Row and column sums are <= 1, total = 2.
    w=[[F(x,20) for x in row] for row in ((7,4,2),(4,6,5),(3,4,5))]
    n=3
    k=2
    u=list(map(sum,w))
    v=list(map(sum,zip(*w)))
    require(sum(u)==k and max(u+v)<1)
    delta=F(1,7)
    gamma=F(1,31)
    cells=range(n)
    def sm(p,t):
        return (p+t)/(1+2*t)
    def mul(vals):
        value=1
        for x in vals: value*=x
        return value
    tests=0
    for f,g in [(lambda i,j:(i+j)%2,lambda i,j:j%2),
                (lambda i,j:0,lambda i,j:i%2)]:
        p=[[sum(w[i][j] for j in cells if f(i,j)==s)/u[i] for s in range(2)] for i in cells]
        q=[[sum(w[i][j] for i in cells if g(i,j)==s)/v[j] for s in range(2)] for j in cells]
        outcomes=list(product((-1,0,1),repeat=n))
        avg=[[0,0] for _ in cells]
        norm=0
        for X in outcomes:
            prob=mul((1-u[i] if x<0 else u[i]*sm(p[i][x],gamma)) for i,x in enumerate(X))
            norm+=prob
            U=[[sum(w[i][j]/k/u[i]/v[j]/sm(p[i][x],delta)
                for i,x in enumerate(X) if f(i,j)==x and g(i,j)==y)
                for y in range(2)] for j in cells]
            for j,y in product(cells,range(2)): avg[j][y]+=prob*U[j][y]
            V=sum(max(0,U[j][y]-(1+2*delta)*q[j][y]/k) for j,y in product(cells,range(2)))
            if X.count(-1)!=1: continue
            for Y in outcomes:
                if Y.count(-1)!=1: continue
                actual=sum(U[j][y]/sm(q[j][y],delta) for j,y in enumerate(Y) if y>=0)
                require(actual<=(1+2*delta)**2+(1+2*delta)*V/delta)
                tests+=1
        require(norm==1)
        for j,y in product(cells,range(2)):
            require(avg[j][y]<=(1+2*delta)*q[j][y]/k)
    return tests

if __name__=='__main__':
    print(list_check(),'list tests and',reweight(),'two-report comparisons passed.')
