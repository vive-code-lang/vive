"""Compare both trees, duplicate identity and original releases against Rust 1.88."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys

from recover_check import CORE, HERE, native

issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / '.lake/build/bin'
source = HERE / 'append.vive'
cases = list(product((0, 1, 4, 9, 17, 65, 257), (0, 1, 4, 13, 67), range(4), range(2)))
tape = ''.join(' '.join(map(str, case)) + '\n' for case in cases)
(out / 'cases.tsv').write_text(tape)
rust = os.environ.get('RUSTC', 'rustc')
sp.run([rust, '--edition=2021', '-O', HERE/'append.rs', '-o', out/'rust'], check=True)
(out/'checked.stdout').write_bytes(sp.check_output([bins/'vive', 'check', source]))

def row(line):
    ok, digest, calls, *releases = line.split()
    return int(ok), int(digest), int(calls), [tuple(map(int, e.split(','))) for e in releases]

def qualify(kind):
    leaf = out/kind
    leaf.mkdir()
    entry = 'append_' + kind
    (leaf/'unit.c').write_bytes(sp.check_output([bins/'nativeC', 'export', source, entry, 'vive_entry_probe']))
    cc = os.environ.get('CC', 'cc')
    for name, flags in [('native', []), ('trace', ['-DTRACE', '-DVIVE_OWNER_TRACE_CAPACITY=256'])]:
        sp.run([cc, '-O2', '-std=c11', '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
                '-I', CORE/'runtime', '-I', leaf, *flags, HERE/'recover_host.c', '-o', leaf/name], check=True)
    stock = sp.check_output([out/'rust', kind], input=tape, text=True).splitlines()
    result = dict(zip(cases, [tuple(map(int, line.split())) for line in stock], strict=True))
    rows = native(leaf/'native', [(*c, -1) for c in cases])
    (leaf/'rust.tsv').write_text('\n'.join(stock)+'\n')
    (leaf/'native.tsv').write_text('\n'.join(rows)+'\n')
    for c, actual in zip(cases, rows, strict=True):
        assert actual == f'1 {result[c][0]}', (c, actual, result[c])

    refs = []
    def reference(c, deny, status, expected):
        flags = [] if deny < 0 else ['--deny-allocation', str(deny)]
        seen = json.loads(sp.check_output([bins/'nativeC', 'reference', source, entry, *map(str, c),
                                           '--fuel', '10000000', *flags]))
        assert seen == dict(status=status, result=expected), (c, deny, seen, expected)
        refs.append(dict(case=c, deny=deny, result=seen))
    for c in [c for c in cases if max(c[:2]) <= 17][::7]:
        reference(c, -1, 'ok', result[c][0])

    originals = setup = refused = 0
    with (leaf/'custody.tsv').open('w') as log:
        for c in [c for c in cases if c[0] <= 9 and c[1] <= 4]:
            baseline = native(leaf/'trace', [(*c, -1)])[0]
            ok, digest, calls, events = row(baseline)
            assert (ok, digest) == (1, result[c][0])
            # The vector of allocation IDs distinguishes equal-ranked original key boxes.
            assert len(set(events)) == len({e[0] for e in events}) == len({e[2] for e in events})
            assert len(events) == (c[0]+c[1]) * (2 if kind == 'map' else 1)
            originals += len(events)
            first_append = calls - (3 if c[0] and c[1] else 0)
            denials = native(leaf/'trace', [(*c, deny) for deny in range(calls+1)])
            for deny, line in enumerate(denials):
                print(*c, deny, line, sep='\t', file=log)
                ok, digest, _, actual = row(line)
                if deny == calls:
                    assert line == baseline
                elif deny < first_append:
                    assert (ok, digest) == (0, 0), (c, deny, line)
                    assert sorted(actual) == sorted(e for e in events if e[0] < deny)
                    setup += 1
                else:
                    assert (ok, digest) == (1, result[c][1]), (c, deny, line, result[c])
                    assert sorted(actual) == sorted(events)
                    refused += 1
                if c == (4, 4, 2, 1) and deny in (0, first_append, calls-1, calls):
                    reference(c, deny, 'ok' if ok else 'err', digest if ok else None)
    (leaf/'reference.json').write_text(json.dumps(refs)+'\n')
    return dict(rust=len(cases), references=len(refs), setup_denials=setup,
                append_denials=refused, original_box_releases=originals)

# Two owners of one tree cannot be passed, and an append that can drop a
# duplicate requires a disposer for the entire displaced pair.
def check_refusals():
    import_path = os.path.relpath(CORE/'std/btree.vive', out)
    cases = {
        'same-tree': ('proc wrong in tree:BTreeMap<word,word> ok = err =\n'
                      '  call btree_append<word,word> tree tree ?\n', 'duplicate slot in call'),
        'unsettled-duplicate': ('resource Ticket order rank:word token:owner\n'
                      'proc wrong in left:BTreeMap<Ticket,word> right:BTreeMap<Ticket,word> ok = err =\n'
                      '  call btree_append<Ticket,word> left right ?\n', 'has no implicit disposer'),
    }
    rejected = {}
    for name, (body, reason) in cases.items():
        path = out/(name+'.vive')
        path.write_text(f'import storage\nimport {import_path}\n'+body+'  return ok\nend\n')
        for mode, args in [('checker', [bins/'vive','check',path]),
                           ('export', [bins/'nativeC','export',path,'wrong','vive_wrong'])]:
            run = sp.run(args, capture_output=True, text=True)
            assert run.returncode and reason in run.stderr, (name,mode,run.stderr)
            rejected[name+'/'+mode] = run.stderr.strip()
    return rejected

results = {kind: qualify(kind) for kind in ('map','set')}
results['refusals'] = check_refusals()
results['source'] = sp.check_output(['git','-C',CORE,'rev-parse','HEAD'],text=True).strip()
results['issuer'] = sp.check_output(['git','-C',issuer,'rev-parse','HEAD'],text=True).strip()
results['rust'] = sp.check_output([rust,'--version'],text=True).strip()
(out/'qualification.json').write_text(json.dumps(results, indent=2)+'\n')
print(results)
