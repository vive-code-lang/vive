from pathlib import Path
import json,os,time,sys,subprocess,runpy
root=Path('/tmp/xatu-deque-iter')
rec=(root/'prepare.jsonl').open('x')
def log(**kw):print(json.dumps(kw,separators=(',',':')),file=rec,flush=True)
class Recorder(subprocess.Popen):
 def __init__(self,args,*a,**k):
    s=time.time_ns();super().__init__(args,*a,**k);log(event='launch',ns=s,pid=self.pid,argv=list(map(str,args)),mask=sorted(os.sched_getaffinity(self.pid)),cwd=str(Path.cwd()))
 def communicate(self,*a,**k):
    o,e=super().communicate(*a,**k);conv=lambda x:x.decode() if isinstance(x,bytes) else x
    log(event='output',ns=time.time_ns(),pid=self.pid,status=self.returncode,stdout=conv(o),stderr=conv(e));return o,e
subprocess.Popen=Recorder
script=root/'core/bench/deque-iteration/measure.py'
sys.argv=[str(script),'--out',str(root/'timing'),'--source-revision',(root/'pin').read_text().strip()]
log(event='driver',ns=time.time_ns(),pid=os.getpid(),argv=sys.argv,toolchains={k:os.getenv(k) for k in ('CC','CXX','RUSTC')})
runpy.run_path(str(script),run_name='__main__')
log(event='driver_exit',ns=time.time_ns(),status=0)
