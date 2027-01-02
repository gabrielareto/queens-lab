"""Reproduce the accepted intervals and log time and peak RSS on Linux."""
from pathlib import Path
import os,subprocess,sys,time
os.chdir(Path(__file__).parent)
def run(name,args,rc=0):
    d=Path(os.environ.get("OUTPUT","runs"))
    d.mkdir(exist_ok=True)
    base_args=['./alpha']+args+['--threads',os.environ.get('THREADS','2'),'--exact']
    if rc==0:base_args+=['--save',str(d/(name+'.txt'))]
    print(name,*base_args,flush=True)
    with (d/(name+'.out')).open('x') as out,(d/(name+'.log')).open('x') as log:
        print(' '.join(base_args),file=log,flush=True)
        t=time.monotonic()
        p=subprocess.Popen(base_args,stdout=out,stderr=log)
        _,s,r=os.wait4(p.pid,0);p.returncode=os.waitstatus_to_exitcode(s)
        print('wall_s',round(time.monotonic()-t,3),'cpu_s',round(r.ru_utime+r.ru_stime,2),'maxrss_KiB',r.ru_maxrss,'exit',p.returncode,file=log)
    print((d/(name+'.log')).read_text()[-430:],flush=True)
    assert p.returncode==rc
    if rc:assert not (d/(name+'.out')).stat().st_size
for t in sys.argv[1:]:
    if t=='fail':run(t,['1e-55','--seed','data/seed.txt','--gmres-cap','1','--reserve-cap','1'],2)
    elif t=='directed':run(t,['1e-55','--seed','data/seed.txt','--solver','directed'])
    elif t=='129ref':run(t,['1e-128','--check','data/D.txt'])
    else:
        u=t.lstrip('rf')
        extra=['--solver','richardson'] if t.startswith('r') else ['--gmres-cap','1'] if t.startswith('f') else []
        run(t,['1e-'+u]+(['--seed','data/seed.txt'] if u in ['75','55'] else [])+extra)
