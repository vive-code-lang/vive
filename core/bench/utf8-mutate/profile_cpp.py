"""Reuse every marked Rust text-edge frame with Clang++ and std::string_view."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

from check import HERE, run


def profile(baseline, out):
    out.mkdir()
    reference = json.loads((baseline/'qualification.json').read_text())
    cxx = os.environ.get('CXX','clang++-18')
    opts = ['-std=c++20','-O3','-march=x86-64-v3','-stdlib=libstdc++']
    run([cxx,*opts,'-c',HERE/'edge_cpp.cc','-o',out/'cpp.o'])
    run(['ar','rcs',out/'libedges.a',out/'cpp.o',baseline/'meter.o'])
    run([os.environ['RUSTC'],'--edition=2021','--cfg','text_cpp','-C','opt-level=3','-C','target-cpu=x86-64-v3',
         HERE/'edge_regions.rs','-L',out,'-l','static=edges','-l','stdc++','-o',out/'run'])
    rows = []
    for row in reference['rows']:
        if row['args'][4] == 4:
            continue
        name=row['case'];trace=out/(name+'.callgrind')
        job=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(trace),
                            out/'run','cpp',*map(str,row['args'])],capture_output=True,text=True,check=True)
        (out/(name+'.stdout')).write_text(job.stdout)
        (out/(name+'.stderr')).write_text(job.stderr)
        assert job.stdout.strip()==row['frame'],name
        rows.append(dict(**row,cpp=int(re.search(r'^totals: (\d+)',trace.read_text(),re.M)[1])))
    meta=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),
              vive_source=reference['source'],vive_issuer=reference['issuer'],rust=reference['rust'],
              clang=run([cxx,'--version']).stdout.splitlines()[0],cpp_flags=opts,
              metric=reference['metric'],rows=rows)
    (out/'qualification.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(len(rows),meta['clang'])

if __name__=='__main__':
    profile(*map(Path,sys.argv[1:]))
