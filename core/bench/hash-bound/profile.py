"""Count instructions in the same complete hash histories across implementations."""
from pathlib import Path
import argparse
import json
import os
import re
import subprocess

from check import HERE, history_cases, run


def controls(out, clang):
    if clang:
        cxx = os.environ.get('CXX', 'clang++')
        builds = {}
        for name, options in [('std', []), ('boost_flat', ['-DVIVE_BENCH_BOOST_FLAT'])]:
            obj = out/(name+'.o')
            run([cxx,'-std=c++20','-O3','-march=x86-64-v3',*options,
                 '-c',HERE/'stock.cpp','-o',obj])
            builds[name] = [obj,'-lstdc++']
        return builds, {'clangxx': run([cxx,'--version']).splitlines()[0]}
    rust = os.environ['RUSTC']
    stock = out/'libstock.a'
    run([rust,'--edition=2021','--crate-type=staticlib','-Copt-level=3','-Ctarget-cpu=x86-64-v3',
         HERE/'stock.rs','-o',stock])
    return {'rust': [stock,'-ldl','-lpthread','-lm']}, {'rust': run([rust,'--version']).strip()}


def profile(issuer, out, clang):
    out.mkdir()
    cc = os.environ['CC']
    libraries, versions = controls(out, clang)
    histories = history_cases()
    tape = ''.join(' '.join(map(str,row))+'\n' for row in histories)
    cases = []
    for mode, name in enumerate(('rotate_map','constant_map','rotate_set','constant_set')):
        source = out/(name+'.c')
        source.write_text(run([issuer/'.lake/build/bin/nativeC','export',HERE/'words.vive',name,'vive_history']))
        flags = [cc,'-O3','-march=x86-64-v3','-std=c11','-DPROFILE','-I',issuer/'runtime']
        native = out/(name+'-vive')
        run([*flags,source,HERE/'history.c','-o',native])
        programs = {'vive': native}
        for arm, link in libraries.items():
            programs[arm] = out/(name+'-'+arm)
            run([*flags,'-DSTOCK_MODE='+str(mode),HERE/'history.c',*link,'-o',programs[arm]])
        if clang:
            expected = run([native], tape)
            for arm, program in programs.items():
                observed = run([program], tape) if arm != 'vive' else expected
                assert observed == expected, (name,arm)
                (out/(name+'-'+arm+'.tsv')).write_text(observed)
        n = 256 if name.startswith('constant') else 4096
        for reserve in (0,1):
            cap = n if reserve else 0
            row = dict(case=name, n=n,seed=17,capacity=cap,reserve=reserve)
            values = []
            for arm, program in programs.items():
                stem = name+'-'+str(reserve)+'-'+arm
                raw = out/(stem+'.callgrind')
                cmd = ['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(raw),program]
                job = subprocess.run(cmd,input=f'{n} 17 {cap} {reserve}\n',text=True,capture_output=True,check=True)
                (out/(stem+'.stdout')).write_text(job.stdout);(out/(stem+'.stderr')).write_text(job.stderr)
                row[arm] = int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1])
                values.append(int(job.stdout))
            assert len(set(values)) == 1, (row,values)
            row['digest'] = values[0]
            cases.append(row)
            print(row,flush=True)
    report=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),
                issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),**versions,
                metric='Callgrind guest instructions around one complete policy map or set history',rows=cases)
    if clang:
        report['functional_histories'] = len(histories) * 4
    (out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('issuer', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('--clang', action='store_true', help='Compare libstdc++ and Boost flat collections')
    args = parser.parse_args()
    profile(args.issuer, args.out, args.clang)
