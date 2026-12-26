"""Non-enumerative checks on an archived triangle. Python 3.10+."""
import csv
import hashlib
import io
import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIGEST = "35f844917ce5c82a2b76eb8d9761ef3f1ea53996140fc2df4979751c8481e1c3"


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def pairs(path, start, end):
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    require(len(rows) == end-start+1, path)
    for i, (j, v) in enumerate(rows, start):
        require(i == j and v >= 0, (i, j, v))
    return [v for j, v in rows]


def audit(q):
    ref = json.loads((HERE/'checks/oeis.json').read_text())
    gf = json.loads((HERE/'checks/gf.json').read_text())
    # D(x) times the supplied column must equal P(x) through x^15.
    for k in range(2, 9):
        p, d = gf[str(k)]['PD']
        require(d[0] == 1, k)
        for n in range(16):
            val = sum(v*q.get((n-i, k), 0) for i, v in enumerate(d) if i <= n)
            require(val == (p[n] if n < len(p) else 0), ('series', k, n))
    for sid, source in ref.items():
        for j, v in enumerate(source['values'], source['offset']):
            if sid == 'A348129':
                n = (math.isqrt(8*j+1)-1)//2
                value = q[n, j-n*(n+1)//2]
            elif sid == 'A287227':
                value = sum(q[j, k] for k in range(j+1))
            elif sid == 'A000170':
                value = q[j, j]
            elif sid == 'A348130':
                value = q[2*j, j]
            elif sid in ('A178721', 'A252593'):
                value = q.get((j, 7 if sid == 'A178721' else 8), 0)
            else:
                raise ValueError(sid)
            require(value == v, (sid, j, v))
    for (n, k), v in q.items():
        require(0 <= v <= math.comb(n, k)**2 * math.factorial(k), (n, k))
        if k in (0, 1):
            require(v == n**(2*k), ('empty/singleton', n, k))
        if k >= 2:
            divisor = 8 if n%2 == 0 and k%2 else 4 if k%4 >= 2 else 2
            require(v%divisor == 0, ('dihedral', n, k))
        if k < n:
            require((k+1)*q[n, k+1] <= (n-k)**2*v, ('insertion', n, k))


def main():
    data = HERE/'checks/archived_triangle.txt'
    values = pairs(data, 0, 135)
    q = {(n,k): values[n*(n+1)//2+k] for n in range(16) for k in range(n+1)}
    require(data.read_bytes() == ''.join(f'{i} {v}\n' for i,v in enumerate(values)).encode(), 'format')
    audit(q)
    require(pairs(HERE/'b348129.txt',0,77) == values[:78], 'reviewed prefix')
    require(pairs(HERE/'evidence/row11.txt', 66, 77) == values[66:78], 'second algorithm')
    require(pairs(HERE/'evidence/repeated-run.txt', 0, 90) == values[:91], 'second run')
    require(hashlib.sha256(data.read_bytes()).hexdigest() == DIGEST, 'archived output changed')
    # Negative control: these tests alone cannot certify the interior coefficients.
    fake = dict(q)
    fake[15,9] += 8
    fake[15,10] -= 8
    audit(fake)
    require(fake != q, 'mutation did not take effect')
    # Changing a known column in a balanced pair must trigger a failed test.
    fake = dict(q)
    fake[15,8] += 8
    fake[15,10] -= 8
    try:
        audit(fake)
    except ValueError as exc:
        require(exc.args[0] == ('series',8,15), 'unexpected failure')
    else:
        raise ValueError('column mutation escaped detection')
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator='\n')
    out.writerow(['index','n','k','count','strongest_additional_check'])
    for (n,k), v in q.items():
        if n <= 10:
            continue
        category = ('elementary' if k <= 1 else 'generating_function' if k <= 8
                    else 'OEIS_diagonal' if k == n else 'second_algorithm' if n == 11
                    else 'same_algorithm_repeat' if n == 12 else 'aggregate_only')
        out.writerow([n*(n+1)//2+k,n,k,v if k<=8 or k==n or n==11 else '',category])
    path = HERE/'extension.csv'
    if sys.argv[1:] == ['--export']:
        path.write_text(buf.getvalue(), encoding='ascii')
    require(path.read_text() == buf.getvalue(), 'extension.csv')
    print('Placements: 66 previous terms and 70 candidates. 50 checked by column or diagonal,')
    print('2 by another archived traversal, 18 lack a separate cell-level check.')
    print('Both mutation tests behaved as specified. No placement search was run.')


if __name__ == '__main__':
    main()
