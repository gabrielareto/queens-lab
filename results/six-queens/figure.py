"""Generate the comparison diagram from the two witnesses, without dependencies."""
from pathlib import Path
from verify import CORNER, COMMON, score
from itertools import product


def draw():
    z=['<svg xmlns="http://www.w3.org/2000/svg" width="1180" height="506" viewBox="0 0 1180 506" role="img">',
       '<title>Six queens. The corner arrangement wins on the 21-board and loses on the 23-board.</title>',
       '<rect width="1180" height="506" rx="8" fill="#fbfaf6"/>',
       '<g font-family="Arial, Helvetica, sans-serif" fill="#183444" text-anchor="middle">']
    for i,(n,pts,title) in enumerate([(21,CORNER,'Corner pattern'),(23,CORNER,'Same six locations'),(23,COMMON,'Persistent pattern')]):
        m=n//2
        origin=195+395*i
        z.append(f'<text x="{origin}" y="36" font-weight="bold" font-size="21">{title}</text>')
        z.append(f'<text x="{origin}" y="64" font-size="17">{n} × {n}   /   {score(n,pts)} covered</text>')
        for x,y in product(range(-m,m+1),repeat=2):
            occupied=(x,y) in pts
            hit=any(a==x or b==y or abs(a-x)==abs(b-y) for a,b in pts)
            color='#17374a' if occupied else '#98d4c8' if hit else '#ebe4d6'
            u,v=origin+15*y,259+15*x
            z.append(f'<rect x="{u-7}" y="{v-7}" width="14" height="14" fill="{color}"/>')
            if occupied:
                z.append(f'<circle cx="{u}" cy="{v}" r="4" fill="white"/>')
    for u,color,word in [(382,'#17374a','Queen'),(540,'#98d4c8','Attacked'),(711,'#ebe4d6','Free')]:
        z.append(f'<rect x="{u}" y="463" width="17" height="17" fill="{color}"/>')
        z.append(f'<text x="{u+27}" y="477" text-anchor="start" font-size="17">{word}</text>')
    return '\n'.join(z+['</g></svg>',''])


if __name__=='__main__':
    Path(__file__).with_name('transition.svg').write_text(draw(),encoding='utf-8')
