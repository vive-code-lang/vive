import json,os,subprocess,time
from pathlib import Path
root=Path("/tmp/xatu-heap-append-release")
repo=Path("/root/code/vive-low-level")
source={"current":"d940b2baaee96f2fec1d2fd1e51d60c28bf7307f","prior":"e77c324741be8f9053a2bb5e93e5f5afd6720708"}
def run(f,cwd,cmd):
    cmd=list(map(str,cmd))
    start=time.time_ns()
    p=subprocess.Popen(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    out,err=p.communicate()
    print(json.dumps(dict(argv=cmd,cwd=str(cwd),pid=p.pid,start_ns=start,end_ns=time.time_ns(),status=p.returncode,stdout=out,stderr=err)),file=f,flush=True)
    if p.returncode: raise RuntimeError((cmd,err,out[-500:]))
    return out
with (root/"build.jsonl").open("x") as f:
    for name,sha in source.items():
        dest=root/name
        core=dest/"core"
        if not core.is_dir():
            dest.mkdir()
            run(f,repo,["git","archive","--output",root/(name+".tar"),sha,"core"])
            run(f,root,["tar","-xf",root/(name+".tar"),"-C",dest])
            run(f,root,["cp","-a","/tmp/xatu-heap-append/core/.lake",core/".lake"])
        print(name,run(f,core,["lake","build"]).splitlines()[-1],flush=True)
        audit=run(f,core,["lake","env","lean","Audit.lean"])
        print(name,audit.strip().splitlines()[-1],flush=True)
