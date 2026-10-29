"""Count the checked range loop independently of validating and owning its source."""
import argparse
import csv
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
core = here.parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('issuer', type=Path)
parser.add_argument('out', type=Path)
parser.add_argument('--borrowed', type=Path, metavar='VIVE', help='run the raw-input client in all three languages')
options = parser.parse_args()
issuer, out = options.issuer, options.out
out.mkdir()
sys.path.insert(0, str(core / 'bench/owned-vector'))
from scoped_ir import read

def run(args):
    p = sp.run(args, capture_output=True, text=True, env=os.environ | {'LD_BIND_NOW': '1'})
    if p.returncode:
        raise RuntimeError((list(map(str,args)), p.returncode, p.stdout[-450:], p.stderr[-1300:]))
    return p.stdout

cc, cxx = '/usr/bin/clang-18', '/usr/bin/clang++-18'
flags = ['-O3', '-march=x86-64-v3']
rustc = os.environ['RUSTC']
version = run([rustc,'--version']).strip()
assert version.startswith('rustc 1.88.0 ')
source = options.borrowed or here / 'ranges.vive'
cxx_mode = ['-DBORROWED_INPUT'] if options.borrowed else []
rust_mode = ['--cfg','borrowed_input'] if options.borrowed else []
bins = issuer / '.lake/build/bin'
checked = run([bins/'vive','check',source])
unit = run([bins/'nativeC','export',source,'ranges','vive_ranges'])
symbol = run(['lean','--run',core/'bench/slice-match/query-only/Worker.lean',source,'ranges','range_loop']).strip()
decl = 'static inline bool '+symbol+'('
assert unit.count(decl) == 2
unit = unit.replace(decl,'__attribute__((noinline)) bool range_loop(').replace(symbol+'(','range_loop(')
(out/'unit.c').write_text(unit)
run([cc,*flags,'-std=c11','-c',here/'ranges.c','-o',out/'main.o'])
run([cc,*flags,'-std=c11','-I',issuer/'runtime',out/'unit.c',out/'main.o','-o',out/'vive'])
run([cxx,*flags,*cxx_mode,'-std=c++20','-stdlib=libstdc++',here/'ranges.cpp',out/'main.o','-o',out/'icu'])
run([rustc,*rust_mode,'--edition=2021','--crate-type=staticlib','-C','opt-level=3','-C','target-cpu=x86-64-v3',
     '-C','panic=abort',here/'ranges.rs','-o',out/'stock.a'])
run([cc,out/'main.o',out/'stock.a','-ldl','-lm','-lpthread','-o',out/'rust'])

rows, profiles, controls = [], [], []
for n, shape, rounds in product((0,7,64,65536),(0,1),(0,64,4096)):
    args = list(map(str,(n,shape,rounds)))
    gold = int(run([out/'rust',*args]))
    row = dict(n=n, shape='mixed' if shape else 'ascii', rounds=rounds)
    for role in ('rust','vive','icu'):
        exe = out/role
        assert int(run([exe,*args])) == gold
        controls.append([role,n,shape,rounds,gold])
        if n < 64 or rounds == 0:
            continue
        for scope,sym in [('whole','vive_ranges'),('views','range_loop')]:
            path = out/f'{role}-{n}-{shape}-{rounds}-{scope}.callgrind'
            assert int(run(['valgrind','--tool=callgrind','--quiet','--collect-atstart=no','--toggle-collect='+sym,
                            '--callgrind-out-file='+str(path),exe,*args])) == gold
            pid, total, edges = read(path,['range_loop'] if scope=='whole' else [])
            if scope == 'whole':
                edge = edges['range_loop']
            else:
                assert total == edge
            row[role+'_'+scope] = total
            profiles.append([pid,role,n,shape,rounds,scope,total,gold])
    if n >= 64 and rounds:
        rows.append(row)
with (out/'paired.tsv').open('w') as f:
    w=csv.DictWriter(f,rows[0],delimiter='\t',lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
for name, data in [('controls',controls),('profiles',profiles)]:
    (out/(name+'.json')).write_text(json.dumps(data)+'\n')
q=dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       rust=version,clang=run([cc,'--version']).splitlines()[0],icu=run(['pkg-config','--modversion','icu-uc']).strip(),
       input_mode='borrowed' if options.borrowed else 'owned',checked=checked.strip(),cells=len(rows),profiles=len(profiles),controls=len(controls))
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n')
print(q)
