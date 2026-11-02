"""Whole Targa UTC24 and XWD numbered, file-stream and stdin workloads."""
from pathlib import Path
from time import monotonic_ns
import json
import os
import subprocess
import sys


def main():
    _,mode,family,role,program,route,operation,path,frames=sys.argv
    path=Path(path);frames=int(frames)
    common=['-nostdin','-v','error'];env=os.environ.copy()
    if family=='xwd':
        env['XWD_ACTOR']=role
        source=['-threads','1','-f','image2' if route=='numbered' else 'xwd_pipe','-i',str(path) if route!='pipe' else 'pipe:0']
        target=['-map','0:v:0','-threads','1','-c:v','rawvideo' if operation=='decode' else 'xwd','-f','rawvideo' if operation=='decode' else 'image2pipe','-y','pipe:1' if mode=='qualify' else os.devnull]
        packet=path.read_bytes() if route=='pipe' else None
    else:
        packet=path.read_bytes()*frames if route=='pipe' else None
        source=['-f','image2','-loop','1','-c:v','targa','-i',str(path)] if route=='file' else ['-f','image2pipe','-frame_size',str(path.stat().st_size),'-c:v','targa','-i','pipe:0']
        target=['-frames:v',str(frames),'-threads','1','-c:v','rawvideo','-f','framecrc','pipe:1']
    start=monotonic_ns()
    output=subprocess.check_output([program,*common,*source,*target],input=packet,env=env)
    elapsed=monotonic_ns()-start
    if mode=='qualify':sys.stdout.buffer.write(output)
    else:print(json.dumps(dict(operation_ns=elapsed,frames=frames,output_bytes=len(output))))


if __name__=='__main__':main()
