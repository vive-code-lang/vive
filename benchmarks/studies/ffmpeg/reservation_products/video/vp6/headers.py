#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Count the original vp6_parse_header Callgrind region in the registered FFmpeg decoder."""
import argparse
import filecmp
import gzip
import json
import os
from pathlib import Path
import sys
import tempfile
import zlib

sys.path.insert(0,str(Path(__file__).resolve().parent))
from measure import functions, host, paths, run_child


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--program',action='append',required=True,metavar='ARM=FFMPEG')
    p.add_argument('--input',action='append',required=True,metavar='NAME=MOVIE')
    p.add_argument('--frames',type=int,default=12)
    p.add_argument('--cpu',type=int,required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    a=p.parse_args();programs=paths(a.program);movies=paths(a.input)
    metadata=host(a.cpu,'clang-18');os.sched_setaffinity(0,{a.cpu})
    a.artifacts.mkdir(parents=True,exist_ok=True)
    result={'host':metadata,'frames':a.frames,'region':'vp6_parse_header','films':{}}
    for name, movie in movies.items():
        cells={}
        with tempfile.TemporaryDirectory(prefix='vp6-header-') as tmp:
            folder=Path(tmp);reference=folder/'stock.pixels';trial=folder/'trial.pixels'
            common=['-nostdin','-v','error','-threads','1','-flags','+bitexact','-i',movie,'-map','0:v:0',
                    '-frames:v',str(a.frames),'-threads:v','1','-c:v','rawvideo','-f','rawvideo','pipe:1']
            run_child([next(iter(programs.values())),*common],reference,folder/'reference.log')
            if not reference.stat().st_size:
                raise ValueError('Reference VP6 decoder returned no active pixels')
            for arm, program in programs.items():
                data=folder/'callgrind.out'
                command=['valgrind','--tool=callgrind','--collect-atstart=no','--instr-atstart=yes',
                         '--toggle-collect=vp6_parse_header','--cache-sim=no','--branch-sim=no',
                         '--callgrind-out-file='+str(data),'--log-file='+str(folder/'valgrind.log'),program,*common]
                usage,_=run_child(command,trial,folder/'decode.log')
                if not filecmp.cmp(reference,trial,shallow=False):
                    raise ValueError(f'{arm} changed the complete VP6 output on {name}')
                profile=functions(data)
                total=int(next(line.split(':',1)[1] for line in data.read_text().splitlines() if line.startswith('summary:')).strip())
                if total<=0:
                    raise ValueError(f'{arm} did not collect the registered VP6 header function')
                (a.artifacts/(name+'-'+arm+'.callgrind.gz')).write_bytes(gzip.compress(data.read_bytes(),mtime=0))
                cells[arm]={'guest_instructions':total,'profile':profile,'process':usage}
            result['films'][name]={'active_bytes':reference.stat().st_size,'crc32':f'{zlib.crc32(reference.read_bytes()):08x}',
                                   'arms':cells}
        print(name,'qualified',flush=True)
    (a.artifacts/'report.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':
    main()
