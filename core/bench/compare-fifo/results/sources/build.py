import json,os,subprocess,time
from pathlib import Path
root=Path("/tmp/xatu-fifo-release")
repo=Path("/root/code/vive-low-level")
source={"current":"c46416acb346f0717d95184a37c3f797a3c93acd"}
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
            run(f,root,["cp","-a","/tmp/xatu-heap-append-release/current/core/.lake",core/".lake"])
        print(name,run(f,core,["lake","build"]).splitlines()[-1],flush=True)
        audit=run(f,core,["lake","env","lean","Audit.lean"])
        print(name,audit.strip().splitlines()[-1],flush=True)
