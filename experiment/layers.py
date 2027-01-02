"""Optional high-memory comparison. Run with the mode-0 executable from this directory."""
import csv, sys, tempfile
from pathlib import Path
from compare import run
if not __debug__: raise SystemExit('enable assertions')
exe=Path(sys.argv[1]).resolve()
with (Path(__file__).parent/'direct.csv').open() as data:
    q={(int(r['n']),r['board']):list(map(int,r['Q'].split())) for r in csv.DictReader(data)}
fields = 'expanded sent peak shared outer lookups readouts rawlast last_nz maxbatch groups join_pairs zetas probes hits sort_s join_s seconds'.split()
out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow('n board run position variant elapsed_s cpu_s rss_KiB'.split()+fields+['Q'])
controls=[('whole',['--full-layer']), ('inverse',[])]
extra=[('guard',['--check-last']), ('two',['--two'])]
for n in ([13] if '--13' in sys.argv else [11]):
    for corner in [False,True]:
        expected=q[n,'corner' if corner else 'full']
        with tempfile.TemporaryDirectory() as dirname:
            path=Path(dirname)/'board.txt'
            path.write_text('#'+'.'*(n-1)+'\n'+('.'*n+'\n')*(n-1))
            for rep in range(2 if n==13 else 4):
                variants=controls if rep%2==0 else controls[::-1]
                if rep==0:variants=variants+extra[:1 if corner else 2]
                for pos,(label,args) in enumerate(variants,1):
                    cmd=[exe,str(n),'0']+([path] if corner else [])+args
                    elapsed,cpu,mem,output,notes=run(cmd)
                    counts=list(map(int,output.split()[2:]))
                    assert expected==counts and len(counts)==n+1,(cmd,output)
                    stats=dict(t.split('=') for t in notes.split())
                    out.writerow([n,'corner' if corner else 'full',rep+1,pos,label,
                        elapsed,cpu,mem]+[stats[f] for f in fields]+[' '.join(map(str,counts))])
                    sys.stdout.flush()
