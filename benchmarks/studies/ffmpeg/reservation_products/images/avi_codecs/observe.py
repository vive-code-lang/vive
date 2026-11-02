"""Collect the VCR1 resident's marked clock or one original Callgrind symbol."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile


def main():
    observer,output,golden,*args = sys.argv[1:]
    with tempfile.TemporaryDirectory() as temp:
        trace = Path(temp)/'marked.cg'
        if observer!='resident':
            args = ['valgrind','--tool=callgrind','--branch-sim=yes','--cache-sim=no','--collect-atstart=no',
                    '--dump-instr=yes','--collect-jumps=yes','--toggle-collect='+observer,'--callgrind-out-file='+str(trace),*args]
        with Path(output).open('wb') as dest:
            result = subprocess.run(args,stdout=dest,stderr=subprocess.PIPE,check=True)
        if Path(output).read_bytes()!=Path(golden).read_bytes():
            raise ValueError('registered AVI decoder changed the independently decoded full planes')
        if observer=='resident':
            match = re.search(rb'resident_ns=(\d+) frames=(\d+)',result.stderr)
            if not match or int(match[1])<=0:
                raise ValueError('the registered AVCodec interval is missing')
            report = dict(operation_ns=int(match[1]),registered_frames=int(match[2]))
        else:
            lines = trace.read_text().splitlines()
            labels = next(s.split()[1:] for s in lines if s.startswith('events:'))
            totals = next(map(int,s.split()[1:]) for s in lines if s.startswith('totals:'))
            report = dict(zip(labels,totals))
        print(json.dumps(report))


if __name__ == '__main__':
    main()
