"""Check the original release IDs of predicate state, visitor state and slice elements."""
from itertools import product
from pathlib import Path
import json
import os
import sys

from check import HERE, MAX, run


def check(core, out):
    out.mkdir()
    source = HERE/'owners.vive'
    bins = core/'.lake/build/bin'
    checked = run([bins/'vive', 'check', source]).strip()
    (out/'unit.c').write_text(run([bins/'nativeC', 'export', source, 'owner_split', 'vive_owner_split']))
    run([os.environ['RUSTC'], '--edition=2021', '-O', HERE/'owners.rs', '-o', out/'rust'])
    for name, flags in [('release', ['-O3']), ('fatal', ['-O2', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        run([os.environ['CC'], *flags, '-std=c11', '-I', out, '-I', core/'runtime', HERE/'owners.c', '-o', out/name])
    cases = set()
    for n, kind, pf, vf in product((0, 1, 2, 5, 9, 16), range(8), (1, 2, MAX), (1, 2, MAX)):
        for back, limit in (product((0,1), (MAX,)) if kind < 3 or kind >= 5 else product((0,), (0,1,2,MAX))):
            cases.add((n, kind, back, limit, pf, vf, MAX))
    for n, kind in product((0, 4, 9), range(8)):
        for denial in range(n+3):
            cases.add((n, kind, 1, 2, 2, 1, denial))
    for n, kind, back, bound, vf in product((0,1,4,7), range(8,13), (0,1), (0,1,2,7,MAX), (1,2,MAX)):
        cases.add((n,kind,back,bound,MAX,vf,MAX))
    for n, kind in product((0,4,9),range(8,13)):
        for denial in range(n+3):
            cases.add((n,kind,1,2,MAX,1,denial))
    cases = sorted(cases)
    wire = ''.join(' '.join(map(str,c))+'\n' for c in cases)
    stock, release, fatal = [run([out/name], wire).splitlines() for name in ('rust', 'release', 'fatal')]
    releases = setups = references = 0
    with (out/'histories.tsv').open('w') as tape, (out/'reference.tsv').open('w') as ref:
        for i, (case, r, a, b) in enumerate(zip(cases, stock, release, fatal, strict=True)):
            assert r == a == b, (case, r, a, b)
            ok, value, attempts, *events = r.split()
            assert len(events) == len({event.split(':')[0] for event in events})
            releases += len(events)
            setups += ok == '0'
            print(*case, r, file=tape)
            if i % 37 == 0 or case[-1] != MAX and i % 5 == 0:
                cmd = [bins/'nativeC', 'reference', source, 'owner_split', *map(str, case[:-1])]
                if case[-1] != MAX: cmd.extend(['--deny-allocation', str(case[-1])])
                report = json.loads(run(cmd))
                expected = dict(status='ok', result=int(value)) if ok == '1' else dict(status='err', result=None)
                assert report == expected, (case, report, expected)
                print(*case, json.dumps(report), file=ref)
                references += 1
    result = dict(cases=len(cases), original_releases=releases, physical_setup_refusals=setups,
                  reference=references, checked=checked, source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),
                  issuer=run(['git','-C',core,'rev-parse','HEAD']).strip(),
                  rust=run([os.environ['RUSTC'],'--version']).strip())
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)


if __name__ == '__main__':
    check(*map(Path,sys.argv[1:]))
