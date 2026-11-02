# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Observe the complete normal packet/PCM output, real seeks, allocation failures and held references."""
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

program,movie=map(Path,sys.argv[1:])
def emit(data):
    sys.stdout.buffer.write(struct.pack('<Q',len(data)))
    sys.stdout.buffer.write(data)

emit(subprocess.check_output([program/'drain',movie]))
emit(subprocess.check_output([program/'ffmpeg','-v','error','-nostdin','-threads','1','-c:a','vorbis','-i',movie,
                              '-map','0:a:0','-c:a','pcm_s16le','-f','s16le','pipe:1']))
with tempfile.TemporaryDirectory() as tmp:
    wire=Path(tmp)/'packets'
    jobs=[('file',-1,0,0,10000,0,0),('pipe',-1,0,0,10000,0,0),('file',0,4,4,32,0,0)]
    jobs.extend(('file',-1,0,0,128,fault,0) for fault in (1,2,4))
    jobs.append(('file',-1,0,0,128,0,1))
    for route,stream,at,start,limit,fault,extra in jobs:
        args=[program/'contact',movie if route=='file' else 'pipe:0','0',wire,str(stream),str(at),str(start),str(limit),str(fault)]
        env=dict(os.environ)
        if extra:
            env['VIV_FORMAT_EXTRA_FAILURE']=str(extra)
        run=subprocess.run(args,input=movie.read_bytes() if route=='pipe' else None,capture_output=True,env=env,check=True)
        emit(run.stdout)
        emit(re.sub(rb' @ 0x[0-9a-fA-F]+',b' @ ADDRESS',run.stderr))
        emit(wire.read_bytes())
