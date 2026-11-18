"""Measure protocol resolution, URL retries and buffered I/O through FFmpeg's native APIs."""
import argparse
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from avformat.protocols.check import observer
CASES = [('url-byte',1200000),('url-fragment',180000),('url-bulk',48000),
         ('avio-byte',2000000),('avio-bulk',48000),('lookup',120000)]


def measure(stock, candidate, *, cc, links, samples, repeats):
    trials = [(name,name,count,[]) for name,count in CASES]
    trials.extend((str(path),'media',9,[path]) for path in samples)
    measurements = {}
    with tempfile.TemporaryDirectory() as temp:
        programs = {name:observer(build,Path(temp)/name,link,cc,HERE/'bench_io.c',cflags=('-O2',))
                    for name,build,link in [('stock',stock,links[0]),('candidate',candidate,links[1])]}
        for label,operation,count,inputs in trials:
            points={'stock':[],'candidate':[]}
            for lap in range(repeats+1):
                for name in (('stock','candidate') if lap%2==0 else ('candidate','stock')):
                    result=subprocess.check_output([programs[name],operation,str(count),*inputs],text=True)
                    _,checksum,wall,cpu=result.split()
                    if lap:
                        points[name].append([int(checksum),int(wall)/count,int(cpu)/count])
            if len({row[0] for series in points.values() for row in series})!=1:
                raise ValueError(f'{label} produced different outputs')
            times={name:{kind:median(row[i] for row in series)
                         for i,kind in ((1,'elapsed_ns_per_op'),(2,'cpu_ns_per_op'))}
                   for name,series in points.items()}
            print(f'{label} CPU ns/op {times["stock"]["cpu_ns_per_op"]:.3f} stock, '
                  f'{times["candidate"]["cpu_ns_per_op"]:.3f} candidate',flush=True)
            measurements[label]={'iterations':count,'median':times,'samples':points}
    return {'machine':platform.machine(),'platform':platform.system(),'stock':str(stock),
            'candidate':str(candidate),'trials':measurements}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock',type=Path);parser.add_argument('candidate',type=Path)
    parser.add_argument('--stock-link',type=Path);parser.add_argument('--candidate-link',type=Path)
    parser.add_argument('--sample',action='append',type=Path,default=[],
                        help='also reopen and demux this real recording to EOF')
    parser.add_argument('--repeats',type=int,default=7);parser.add_argument('--out',type=Path)
    parser.add_argument('--cc',default=os.environ.get('CC','clang'))
    args=parser.parse_args()
    result=measure(args.stock.resolve(),args.candidate.resolve(),cc=args.cc,
                   links=(args.stock_link,args.candidate_link),samples=args.sample,repeats=args.repeats)
    if args.out:
        args.out.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    main()
