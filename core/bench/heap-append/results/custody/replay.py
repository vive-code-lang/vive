import json,os,shutil,subprocess,sys,time
from pathlib import Path
from importlib import import_module
root=Path("/tmp/xatu-heap-append")
core=root/"core";sys.path.insert(0,str(core))
fixture=import_module("bench.heap-append.check")
compiler=sys.argv[1]
dest=root/"replay"/compiler;dest.mkdir(parents=True)
log=(dest/"dispatch.jsonl").open("x")
class Recorded(subprocess.Popen):
    def __init__(self,args,*rest,**kw):
        self.start=time.time_ns();kw["stderr"]=subprocess.PIPE;super().__init__(args,*rest,**kw)
        self.cmd=list(map(str,args))
    def communicate(self,input=None,**kw):
        out,err=super().communicate(input,**kw)
        print(json.dumps(dict(argv=self.cmd,pid=self.pid,start_ns=self.start,end_ns=time.time_ns(),
                              rc=self.returncode,stdin=input,stdout=out,stderr=err),default=lambda x:x.decode()),file=log,flush=True)
        return out,err
subprocess.Popen=Recorded
counts=fixture.probe.check(fixture.HERE/"custody.vive","heap_append_trace",fixture.cases(),
                           fixture.expected,True,dest)
print("replay exact history/reference counts",*counts,"compiler",os.environ["CC"])
