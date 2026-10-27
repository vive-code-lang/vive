import csv,json,subprocess,os,sys,time
from pathlib import Path
from importlib import import_module
root=Path('/tmp/xatu-vec-iter'); src=root/'back-static'; out=src/'paired';out.mkdir()
sys.path.insert(0,str(root/'core'))
oracle=import_module('bench.vector-iteration.measure').digest
rec=(src/'comparison-prepare.jsonl').open('x')
def run(argv):
    argv=list(map(str,argv));now=time.time_ns();p=subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    mask=sorted(os.sched_getaffinity(p.pid));o,e=p.communicate()
    print(json.dumps(dict(argv=argv,pid=p.pid,start_ns=now,end_ns=time.time_ns(),mask=mask,status=p.returncode,stdout=o,stderr=e),separators=(',',':')),file=rec,flush=True)
    assert not p.returncode,(argv,e)
    return o,e
base=root/'timing'
with (out/'allocations.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('case','n','mode','app','allocations','frees','resizes','size16','digest','malloc','calloc','initial_realloc'))
    for arm,exe,obj,linker in [('vive',src/'public',src/'public.o','clang'),('previous',base/'iter_words-vive',None,'clang'),('rust',src/'rust',src/'fixed.a','clang'),('cpp',src/'cpp',src/'fixed.o','clang++')]:
        timer=out/('iter_words-'+arm);timer.symlink_to(exe)
        audit=out/(timer.name+'-audit')
        if obj:
            run(['/usr/bin/'+linker,base/('iter_words-'+arm+'-audit-clock.o'),base/'audit.o',obj,'-pthread','-lm','-ldl','-o',audit])
        else:audit.symlink_to(base/'iter_words-vive-audit')
        for n in (0,1,2,4,16,32,4096,65536):
            o,e=run([timer,n,1,1]);assert int(o.split()[0])==oracle('iter_words',n,1) and not e
            if n>=4096:
                o,e=run([audit,n,1,1]);d=int(o.split()[0]);assert d==oracle('iter_words',n,1)
                m,c,i,f,r,s=map(int,e.split());assert m+c+i==f and s==0
                w.writerow(('iter_words',n,1,arm,m+c+i,f,r,s,d,m,c,i))
print('32 whole outputs and 8 audits matched')
