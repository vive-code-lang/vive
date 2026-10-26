import json,os,runpy,subprocess,sys,time
from pathlib import Path

root=Path("/tmp/xatu-fifo-release")
ledger=(root/"capacity-dispatch.jsonl").open("x")
def record(x):
    print(json.dumps(x,separators=(",",":")),file=ledger,flush=True)
class Recorded(subprocess.Popen):
    def __init__(self,args,*other,**kwargs):
        start=time.time_ns()
        super().__init__(args,*other,**kwargs)
        record(dict(event="launch",ns=start,pid=self.pid,child_affinity=sorted(os.sched_getaffinity(self.pid)),cwd=str(kwargs.get("cwd") or Path.cwd()),argv=list(map(str,args))))
    def communicate(self,*args,**kwargs):
        out,err=super().communicate(*args,**kwargs)
        record(dict(event="output",ns=time.time_ns(),pid=self.pid,stdout=out,stderr=err))
        return out,err
    def __exit__(self,*args):
        result=super().__exit__(*args)
        record(dict(event="exit",ns=time.time_ns(),pid=self.pid,status=self.returncode))
        return result
subprocess.Popen=Recorded
script,*parameters=sys.argv[1:];sys.argv=[script,*parameters]
record(dict(event="driver",ns=time.time_ns(),argv=sys.argv,cwd=str(Path.cwd()),
            compilers={k:os.environ.get(k) for k in ("CC","CXX","RUSTC")}))
runpy.run_path(script,run_name="__main__")
record(dict(event="driver_exit",ns=time.time_ns(),status=0))
