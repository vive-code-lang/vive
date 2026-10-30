"""Count instructions for complete octet-key map histories with matched hashing."""
from pathlib import Path
import json
import os
import re
import subprocess as sp
import sys

from check_collections import HERE, run


def profile(issuer, out, compiled):
    out.mkdir()
    subject = HERE/'collections.vive'
    cc, rust = os.environ['CC'], os.environ['RUSTC']
    run(['git','-C',issuer,'diff','--quiet',compiled,'HEAD','--',
         'core/Vive','core/runtime','core/std/structural_keys.vive'])
    (out/'unit.c').write_text(run([issuer/'.lake/build/bin/nativeC','export',subject,
                                   'collections','vive_octet_collections']))
    run([rust,'--edition=2021','--crate-type=staticlib','-C','opt-level=3',
         '-C','target-cpu=x86-64-v3',HERE/'collection_regions.rs','-o',out/'stock.a'])
    flags = ['-O3','-march=x86-64-v3','-std=c11','-I',issuer/'runtime','-I',out]
    run([cc,*flags,'-DVIVE_OCTET_COLLECTION',HERE/'collection_region.c','-o',out/'vive'])
    run([cc,*flags,HERE/'collection_region.c',out/'stock.a','-lpthread','-ldl','-lm','-o',out/'rust'])
    cases = [('empty',0,0,4),('ascending-16',0,16,32),('ascending-256',0,256,256),
             ('reverse-256',1,256,256),('permuted-256',2,256,256),
             ('repeated-1024',2,1024,512),('eight-keys-4096',3,4096,512)]
    rows=[]
    for case,order,n,q in cases:
        args = list(map(str,(order,n,q)))
        row={'case':case,'inserts':n,'queries':q}
        for role in ['rust','vive']:
            trace=out/f'{case}-{role}.callgrind'
            cmd=['valgrind','--tool=callgrind','--instr-atstart=no',
                 '--callgrind-out-file='+str(trace),str(out/role),*args]
            result=sp.run(cmd,capture_output=True,text=True,check=True)
            (out/f'{case}-{role}.frame').write_text(result.stdout)
            (out/f'{case}-{role}.stderr').write_text(result.stderr)
            total = int(re.search(r'^totals: (\d+)$',trace.read_text(),re.M).group(1))
            collected = int(re.search(r'Collected\s*:\s*(\d+)',result.stderr).group(1))
            assert total == collected and total > 0
            row[role] = total
        assert (out/f'{case}-rust.frame').read_bytes()==(out/f'{case}-vive.frame').read_bytes()
        row['output_bytes']=int((out/f'{case}-rust.frame').read_text().split(' ',1)[0])
        rows.append(row)
    result=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=compiled,
                rust=run([rust,'--version']).strip(),metric='Callgrind guest instructions for ordinary construction, insertions, queries, full BTreeMap pop_first, frame writes and destruction; input generation and frame verification are outside.',rows=rows)
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(rows)


if __name__=='__main__': profile(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),sys.argv[3])
