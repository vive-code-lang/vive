from pathlib import Path
import os,json,sys,time,subprocess
from importlib import import_module
root=Path('/tmp/xatu-heap-placement')
core=Path('/tmp/xatu-heap-append-release/current/core')
sys.path.insert(0,str(core))
measure=import_module('bench.algorithms.measure').measure
oracle=import_module('bench.heap-append.measure').digest
out=root/'timing'
out.mkdir()
kinds=('append_words','append_owners');arms=('vive','geo','adopt','both')
for kind in kinds:
    for arm in arms: (out/(kind+'-'+arm)).symlink_to(root/'products'/kind/(kind+'-'+arm))
record=(root/'dispatch.jsonl').open('x')
def log(**kw):print(json.dumps(kw,separators=(',',':')),file=record,flush=True)
class Receipt(subprocess.Popen):
    def __init__(self,args,*a,**k):
        start=time.time_ns();super().__init__(args,*a,**k)
        log(event='launch',ns=start,pid=self.pid,argv=list(map(str,args)),mask=sorted(os.sched_getaffinity(self.pid)))
    def communicate(self,*a,**k):
        output=super().communicate(*a,**k)
        log(event='output',ns=time.time_ns(),pid=self.pid,status=self.returncode,stdout=output[0],stderr=output[1])
        return output
subprocess.Popen=Receipt
log(event='driver',ns=time.time_ns(),pid=os.getpid(),mask=sorted(os.sched_getaffinity(0)))
measure(out,30,[(k,m) for k in kinds for m in range(4)],oracle=oracle,repeats=1,apps=arms,target_ms=180)
log(event='driver_exit',ns=time.time_ns(),status=0)
