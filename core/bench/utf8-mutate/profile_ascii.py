"""Count marked text traversal and verify complete result streams with Rust."""
from pathlib import Path
import json
import os
import re
import subprocess as sp
import sys
from check import HERE, run


def profile(issuer, out, lines=False, unicode_spaces=False):
    out.mkdir()
    source=HERE/'ascii_region.vive'
    cc,rust=os.environ['CC'],os.environ['RUSTC']
    (out/'unit.c').write_text(run([issuer/'.lake/build/bin/nativeC','export',source,'ascii_region','vive_ascii_region','--trust-foreign-module',source]).stdout)
    for name,path in [('unit',out/'unit.c'),('meter',HERE.parent/'utf8-owned-bytes/meter.c')]:
        run([cc,'-std=c11','-O3','-march=x86-64-v3','-I',issuer/'runtime','-c',path,'-o',out/(name+'.o')])
    run(['ar','rcs',out/'libascii.a',out/'unit.o',out/'meter.o'])
    exe=out/'regions'
    run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',HERE/'ascii_regions.rs','-L',out,'-l','static=ascii','-o',exe])
    rows=[]
    if unicode_spaces:
        cases=[('spaces',65536),('solid',65536),('dense',8192),('unicode',8192),
               ('vertical',8192),('edges',65536),('wide-space',8192)]
        operations=range(9,15)
    elif lines:
        cases=[('long-line',32768),('lf',8192),('crlf',8192),('blank',8192),('unicode-lines',8192),('stray-cr',8192)]
        operations=range(6,9)
    else:
        cases=[('spaces',65536),('solid',65536),('dense',8192),('unicode',8192),('vertical',8192),('edges',65536)]
        operations=range(6)
    for case,n in cases:
        for op in operations:
            row=dict(case=case,n=n,operation=op)
            frames=[]
            for role in ['rust','vive']:
                key=f'{case}-{op}-{role}';trace=out/(key+'.callgrind')
                job=sp.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(trace),exe,role,case,str(n),str(op)],text=True,capture_output=True,check=True)
                (out/(key+'.stdout')).write_text(job.stdout);(out/(key+'.stderr')).write_text(job.stderr)
                value=int(re.search(r'^totals: (\d+)$',trace.read_text(),re.M).group(1))
                assert value>0 and value==int(re.search(r'Collected\s*:\s*(\d+)',job.stderr).group(1))
                row[role]=value;frames.append(job.stdout.strip())
            assert frames[0]==frames[1]
            row['frame']=frames[0];rows.append(row)
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),
           issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),
           metric='Guest instructions for checked text traversal and its scalar length result. String construction and the full byte-for-byte replay are outside.',rows=rows)
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(len(rows))


if __name__=='__main__':profile(Path(sys.argv[1]),Path(sys.argv[2]),'--lines' in sys.argv[3:],'--unicode' in sys.argv[3:])
