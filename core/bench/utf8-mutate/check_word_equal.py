"""Check immutable word equality on shared, separate, nested and empty storage."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

from check import HERE, MAX, run, run_lean


def cases():
    spans = [(a, n) for a in range(10) for n in range(10-a)]
    spans += [(10, 0), (1, 9), (9, 1), (MAX, 1), (1, MAX), (MAX, 0)]
    for i, (mode, left, right) in enumerate(product(range(4), spans, spans)):
        row = (mode, *left, *right)
        yield (*row, MAX)
        if i % 13 == 0 and mode != 3:
            for denied in range(1 if mode == 0 else 2):
                yield (*row, denied)


def qualify(issuer, out):
    out.mkdir()
    bins = issuer/'.lake/build/bin'
    src = HERE/'word_equal.vive'
    checked = run([bins/'vive', 'check', src]).stdout.strip()
    rust = os.environ['RUSTC']
    version = run([rust, '--version']).stdout.strip()
    assert version.startswith('rustc 1.88.0 ')
    run([rust, '--edition=2021', '-O', HERE/'word_equal.rs', '-o', out/'stock'])
    rows = list(cases())
    tape = ''.join(' '.join(map(str, row))+'\n' for row in rows)
    (out/'cases.txt').write_text(tape)
    gold = run([out/'stock'], tape).stdout
    (out/'rust.txt').write_text(gold)
    (out/'unit.c').write_text(run([bins/'nativeC', 'export', src, 'word_equal', 'vive_word_equal']).stdout)
    for arm, flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe = out/arm
        run([os.environ['CC'], *flags, '-std=c11', '-I', issuer/'runtime', '-I', out, HERE/'word_equal.c', '-o', exe])
        actual = run([exe], tape).stdout
        (out/(arm+'.txt')).write_text(actual)
        for i, (want, got) in enumerate(zip(gold.splitlines(), actual.splitlines(), strict=True)):
            assert want == got, (arm, rows[i], want, got)
    ref_rows = 0
    with (out/'reference.tsv').open('w') as ref:
        for i, (row, result) in enumerate(zip(rows, gold.splitlines(), strict=True)):
            if i % 149 == 0 or row[-1] != MAX and i % 17 == 0:
                print(*row, result, file=ref)
                ref_rows += 1
    ref = run_lean(issuer, HERE/'WordEqual.lean', src, out/'reference.tsv')
    assert ref == f'{ref_rows} checked word comparisons', ref
    bad = {}
    for name, entry, diagnostic in [
        ('word-equal-float','float_words','slice.equal requires slices of the same integer type'),
        ('word-equal-loan','mutate_after_comparison',"'data' has a live read span or reference"),
    ]:
        path = HERE/(name+'.vive')
        bad[name] = {}
        for route, cmd in [('check',[bins/'vive','check',path]),('reference',[bins/'nativeC','reference',path,entry]),
                           ('export',[bins/'nativeC','export',path,entry,'bad'])]:
            result = subprocess.run(cmd,capture_output=True,text=True)
            assert result.returncode == 1 and diagnostic in result.stderr, (name, route, result)
            bad[name][route] = result.stderr.strip()
    outcome = [line.split() for line in gold.splitlines()]
    summary = dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),
                   issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),
                   checked=checked,rust=version,ordinary=sum(row[-1]==MAX for row in rows),
                   denied=sum(row[-1]!=MAX for row in rows),equal=sum(r[2]=='1' for r in outcome),
                   unequal=sum(r[2]=='0' for r in outcome),refused=sum(r[0]=='0' for r in outcome),
                   reference=ref,negative=bad)
    (out/'qualification.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)


if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
