"""Count guest instructions while the same Rust and Vive callers split and reverse."""
import argparse
from pathlib import Path
import json
import os
import re
import subprocess

from check import HERE, MAX, run


def profile(core, out, groups, edges):
    out.mkdir()
    source = HERE/'measure.vive'
    cpp = out/'split.c'
    cpp.write_text(run([core/'.lake/build/bin/nativeC', 'export', source, 'split_words',
                        'vive_split_words', '--trust-foreign-module', source]))
    marker = HERE.parents[1]/'typed-slice-loans/lexical/rotation_meter.c'
    for name, body in [('split',cpp),('meter',marker)]:
        run([os.environ['CC'], '-O3', '-march=x86-64-v3', '-std=c11', '-I',core/'runtime',
             '-c',body,'-o',out/(name+'.o')])
    run(['ar','rcs',out/'libsplit.a',out/'split.o',out/'meter.o'])
    run([os.environ['RUSTC'],'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',
         HERE/'measure.rs','-L',out,'-l','static=split','-o',out/'client'])
    shapes = [(0,0,0,MAX), (7,0,0,MAX), (7,0,1,MAX), (127,1,1,MAX),
              (7,2,0,MAX), (7,2,1,MAX), (MAX,0,0,MAX), (7,3,0,1), (7,4,0,7)]
    if groups:
        shapes = [(mask, 5, alternate, MAX) for mask in (0, 7, 127, MAX) for alternate in (0, 1)]
        shapes += [(mask, kind, interior, MAX) for mask in (0, 7, MAX) for kind in (6, 7) for interior in (0, 1)]
    if edges:
        shapes = [(width, kind, 0, limit) for width, kind, limit in (
            (1,8,MAX), (8,8,MAX), (128,8,MAX), (8,9,MAX), (8,10,MAX),
            (1,11,MAX), (1,12,MAX), (1,13,MAX), (8,8,1), (8,10,1))]
    rows = []
    for n in (4096,65536):
        for mask,kind,alternate,limit in shapes:
            case = (n,mask,kind,alternate,limit)
            row = dict(zip(('n','mask','kind','alternate','limit'),case,strict=True))
            digests = []
            for arm in ('vive','rust'):
                stem = '-'.join(map(str,case))+'-'+arm
                raw = out/(stem+'.callgrind')
                job = subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no',
                                      '--callgrind-out-file='+str(raw),out/'client',arm,*map(str,case)],
                                     capture_output=True,text=True,check=True)
                (out/(stem+'.stdout')).write_text(job.stdout)
                (out/(stem+'.stderr')).write_text(job.stderr)
                row[arm] = int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1])
                digests.append(int(job.stdout))
            assert digests[0] == digests[1], (row,digests)
            row['digest'] = digests[0]
            rows.append(row)
            print(row,flush=True)
    evidence=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),
                  issuer=run(['git','-C',core,'rev-parse','HEAD']).strip(),
                  rust=run([os.environ['RUSTC'],'--version']).strip(),
                  metric=('Callgrind guest instructions for cursor construction, one-sided takes and close' if edges else
                          'Callgrind guest instructions for cursor construction, predicate searches, chunk reversals and close'),rows=rows)
    (out/'qualification.json').write_text(json.dumps(evidence,indent=2)+'\n')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('core', type=Path)
    parser.add_argument('out', type=Path)
    method = parser.add_mutually_exclusive_group()
    method.add_argument('--groups', action='store_true')
    method.add_argument('--edges', action='store_true')
    args = parser.parse_args()
    profile(args.core, args.out, args.groups, args.edges)
