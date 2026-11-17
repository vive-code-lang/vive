"""Time public buffered AVIO on reused in-memory 32 KiB callback buffers."""
import argparse
import json
import platform
import subprocess
import sys
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build',type=Path)
    parser.add_argument('--ffmpeg-ports',type=Path,default=Path(__file__).resolve().parents[3])
    parser.add_argument('--cc',default='clang')
    parser.add_argument('--save',type=Path,required=True)
    args=parser.parse_args()
    sys.path.insert(0,str(args.ffmpeg_ports.resolve()))
    from avformat.protocols.check import observer
    base=args.build.resolve()
    record={'host':platform.node(),'machine':platform.machine(),'unit':'ns per AVIO call','samples':{},'median_cpu_ns':{}}
    with TemporaryDirectory() as work:
        exes={k:observer(base/k,Path(work)/k,base/'link',args.cc,
                         Path(__file__).with_name('bench.c'),cflags=('-O3',)) for k in ('stock','vive')}
        for case,count in [('r8',5000000),('w8',5000000),('rl32',2000000),('wb32',2000000),
                           ('r16',1500000),('w16',1500000),('r4096',96000),('w4096',96000)]:
            runs={k:[] for k in exes}
            for i in range(8):
                for k in (tuple(exes) if i%2==0 else reversed(exes)):
                    value,wall,cpu=map(int,subprocess.check_output([exes[k],case,str(count)],text=True).split())
                    if i:runs[k].append([value,wall/count,cpu/count])
            values={row[0] for rows in runs.values() for row in rows}
            if len(values)!=1:raise ValueError((case,values))
            record['samples'][case]=runs
            table={k:round(median(row[2] for row in rows),3) for k,rows in runs.items()}
            record['median_cpu_ns'][case]=table
            print(case,table,flush=True)
    args.save.write_text(json.dumps(record,indent=2)+'\n')

if __name__=='__main__': main()
