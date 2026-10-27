from pathlib import Path
import json,os,subprocess,sys,time
from importlib import import_module
root=Path('/tmp/xatu-vec-iter')
sys.path.insert(0,str(root/'core'))
algo=import_module('bench.algorithms.measure')
oracle=import_module('bench.vector-iteration.measure').digest
out=root/'back-static/paired'
rec=(root/'back-static/dispatch.jsonl').open('x')
def log(**kw):print(json.dumps(kw,separators=(',',':')),file=rec,flush=True)
class Receipt(subprocess.Popen):
 def __init__(self,args,*a,**kw):
    s=time.time_ns();super().__init__(args,*a,**kw);log(event='launch',ns=s,pid=self.pid,argv=list(map(str,args)),mask=sorted(os.sched_getaffinity(self.pid)))
 def communicate(self,*a,**kw):
    o,e=super().communicate(*a,**kw);log(event='output',ns=time.time_ns(),pid=self.pid,status=self.returncode,stdout=o,stderr=e);return o,e
subprocess.Popen=Receipt
log(event='driver',ns=time.time_ns(),pid=os.getpid(),mask=sorted(os.sched_getaffinity(0)))
algo.measure(out,32,[('iter_words',1)],oracle=oracle,repeats=4,apps=('vive','previous','rust','cpp'),target_ms=360)
log(event='driver_exit',ns=time.time_ns(),status=0)
