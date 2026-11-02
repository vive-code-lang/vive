from pathlib import Path
import json,subprocess,sys,time,os
from importlib import import_module
root=Path('/tmp/xatu-heap-placement');out=root/'trim'
sys.path.insert(0,'/tmp/xatu-heap-append-release/current/core')
algo=import_module('bench.algorithms.measure');algo.SIZES=(65536,)
oracle=import_module('bench.heap-append.measure').digest
apps=('vive','geo','vive_high','geo_high')
for app in apps:(out/('append_words-'+app)).symlink_to(root/'products/append_words'/('append_words-'+app.split('_')[0]))
record=(out/'dispatch.jsonl').open('x')
def log(**kw): print(json.dumps(kw,separators=(',',':')),file=record,flush=True)
def config(app):return dict(MALLOC_MMAP_THRESHOLD_='2097152',MALLOC_TOP_PAD_='131072',MALLOC_TRIM_THRESHOLD_='8388608' if app.endswith('_high') else '131072')
class Receipt(subprocess.Popen):
 def __init__(self,args,*a,**kw):
    s=time.time_ns();settings=config(str(args[0]).split('append_words-')[-1])
    kw['env']={**os.environ,**settings};super().__init__(args,*a,**kw)
    log(event='launch',ns=s,pid=self.pid,argv=list(map(str,args)),mask=sorted(os.sched_getaffinity(self.pid)),allocator=settings)
 def communicate(self,*a,**kw):
    o,e=super().communicate(*a,**kw);log(event='output',ns=time.time_ns(),pid=self.pid,status=self.returncode,stdout=o,stderr=e);return o,e
subprocess.Popen=Receipt
log(event='driver',pid=os.getpid(),ns=time.time_ns(),mask=sorted(os.sched_getaffinity(0)))
algo.measure(out,30,[('append_words',1),('append_words',2)],oracle=oracle,repeats=1,apps=apps,target_ms=180)
log(event='driver_exit',ns=time.time_ns(),status=0)
