import csv, subprocess, sys, os, time, tempfile
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
def run(cmd):
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start=time.monotonic()
        p=subprocess.Popen(cmd,stdout=out,stderr=err)
        _,status,usage=os.wait4(p.pid,0)
        dt=time.monotonic()-start
        p.returncode=os.waitstatus_to_exitcode(status)
        out.seek(0)
        err.seek(0)
        st=err.read().decode().strip()
        if p.returncode:raise RuntimeError((cmd,p.returncode,st))
        return (round(dt,6),round(usage.ru_utime+usage.ru_stime,6),usage.ru_maxrss,
                out.read().decode().strip(),st)

def main():
    a,b=[Path(x).resolve() for x in sys.argv[1:3]]
    data=csv.writer(sys.stdout,lineterminator='\n')
    data.writerow('n board run position variant elapsed_s cpu_s rss_KiB Q'.split())
    with tempfile.TemporaryDirectory() as root:
        board=Path(root)/'board.txt'
        for n in range(1,14 if '--long' in sys.argv else 10):
            for corner in [False,True]:
                board.write_text('#'+'.'*(n-1)+'\n'+('.'*n+'\n')*(n-1))
                opt=[board] if corner else []
                modes=[('direct',[b,str(n),*opt]),('signed',[a,str(n),'0',*opt])]
                if n<=10: modes.append(('plain',[b,str(n),*opt,'--plain']))
                ref=None
                for rep in range(3 if n>=11 and not corner else 1):
                    for pos,(label,cmd) in enumerate(modes[::-1] if rep%2 else modes,1):
                        dt,cpu,rss,answer,_=run(cmd)
                        q=list(map(int,answer.split()))
                        assert q[:4]==[n,0,1,n*n-int(corner)] and len(q)==n+3
                        if ref is None:ref=q
                        assert q==ref,(cmd,q,ref)
                        data.writerow([n,'corner' if corner else 'full',rep+1,pos,label,
                                       dt,cpu,rss,' '.join(map(str,q[2:]))])
                        sys.stdout.flush()
if __name__=='__main__':main()
