"""Compare checked hash policies with the same Rust BuildHasher histories."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

from check import HERE, run


def profile(issuer, out):
    out.mkdir()
    cc, rust = os.environ['CC'], os.environ['RUSTC']
    stock = out/'libstock.a'
    run([rust,'--edition=2021','--crate-type=staticlib','-Copt-level=3','-Ctarget-cpu=x86-64-v3',
         HERE/'stock.rs','-o',stock])
    cases = []
    for mode, name in enumerate(('rotate_map','constant_map','rotate_set','constant_set')):
        source = out/(name+'.c')
        source.write_text(run([issuer/'.lake/build/bin/nativeC','export',HERE/'words.vive',name,'vive_history']))
        flags = [cc,'-O3','-march=x86-64-v3','-std=c11','-DPROFILE','-I',issuer/'runtime']
        native, reference = out/(name+'-vive'), out/(name+'-rust')
        run([*flags,source,HERE/'history.c','-o',native])
        run([*flags,'-DSTOCK_MODE='+str(mode),HERE/'history.c',stock,'-ldl','-lpthread','-lm','-o',reference])
        n = 256 if name.startswith('constant') else 4096
        for reserve in (0,1):
            cap = n if reserve else 0
            row = dict(case=name, n=n,seed=17,capacity=cap,reserve=reserve)
            values = []
            for arm, program in [('vive',native),('rust',reference)]:
                stem = name+'-'+str(reserve)+'-'+arm
                raw = out/(stem+'.callgrind')
                cmd = ['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(raw),program]
                job = subprocess.run(cmd,input=f'{n} 17 {cap} {reserve}\n',text=True,capture_output=True,check=True)
                (out/(stem+'.stdout')).write_text(job.stdout);(out/(stem+'.stderr')).write_text(job.stderr)
                row[arm] = int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1])
                values.append(int(job.stdout))
            assert values[0] == values[1], (row,values)
            row['digest'] = values[0]
            cases.append(row)
            print(row,flush=True)
    report=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),
                issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),rust=run([rust,'--version']).strip(),
                metric='Callgrind guest instructions around one complete policy map or set history',rows=cases)
    (out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__ == '__main__':
    profile(*map(Path,sys.argv[1:]))
