"""Compare complete predicate, visitor and element histories with Rust 1.88."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'linked-extract'))
from replay import run

MAX = 2**64 - 1


def histories():
    for n, trim, limit, vary, vf in product((0, 1, 4, 7), (0, 1, 16, 17, 35), (0, 1, 2, 4, MAX), (0, 1), (MAX, 1, 3)):
        for actions in ((0, 1, 2, 3, 4), (4, 3, 1, 2, 0), (2, 0, 2), (1, 1, 0)):
            tape = sum(op << (3*i) for i, op in enumerate(actions))
            yield n, trim, 8, limit, tape, len(actions), MAX, vf, vary, MAX
    for deny in range(4):
        yield 4, 17, 8, 1, 0, 4, MAX, 1, 0, deny
    for n, kind, mask, stateful in product((0, 1, 4, 9), (6, 7), (0, 0x55, 0xff), (0, 1)):
        for first, end in {(0, n), (n, n), (n//3, n-n//3)}:
            for pf, vf in ((MAX, MAX), (1, MAX), (3, MAX), (MAX, 1), (MAX, 2)):
                yield n, mask, kind, first, end, n+1, pf, vf, stateful, MAX
    for n, mask, pattern, stateful in product((0, 1, 2, 3, 6, 11), (0, 0x55, 0x81, 0xff), (0, MAX, 0b10101), (0, 1)):
        for pf, vf in ((MAX, MAX), (1, MAX), (2, 1), (4, MAX), (MAX, 1), (MAX, 3)):
            yield n, mask, 5, MAX, pattern, n + 3, pf, vf, stateful, MAX
        yield n, mask, 5, MAX, pattern, 1, MAX, MAX, stateful, MAX
    for n, steps, deny in product((0, 4), (0, 4), range(4)):
        yield n, 0x55, 5, MAX, 5, steps, MAX, MAX, 1, deny
    for n in range(6):
        for mask, stateful in product(range(1 << n), (0, 1)):
            for kind in range(3):
                for pattern in (0, MAX, 0b10101):
                    yield n, mask, kind, MAX, pattern, n+3, MAX, MAX, stateful, MAX
            for kind in (3, 4):
                for limit in (0, 1, 2, 4, MAX):
                    yield n, mask, kind, limit, 0, n+3, MAX, MAX, stateful, MAX
    for n, mask, kind, pattern in product((1, 3, 6, 8), (0, 1, 0x55, 0xff), range(5), (0, 0b101)):
        for pf, vf in ((1, MAX), (2, MAX), (4, MAX), (MAX, 1), (MAX, 3), (2, 1)):
            yield n, mask, kind, 2, pattern, n+3, pf, vf, 1, MAX
        for steps in (0, 1):
            yield n, mask, kind, MAX, pattern, steps, MAX, MAX, 0, MAX
    for n, steps, kind in product((0, 4), (0, 4), range(5)):
        for deny in (0, 1, 2, 3):
            yield n, 0x55, kind, 2, 5, steps, MAX, MAX, 1, deny


def check(core, output):
    output.mkdir()
    bins = core / '.lake/build/bin'
    source = HERE / 'probe.vive'
    checked = run([bins/'vive', 'check', source]).strip()
    bad = HERE / 'bounded-back.vive'
    controls = {}
    for name, command in [('vive', ['check', bad]), ('nativeC', ['export', bad, 'wrong', 'wrong'])]:
        process = subprocess.run([bins/name, *command], text=True, capture_output=True)
        assert process.returncode == 1 and 'MutableSplit' in process.stderr, (command, process.stderr)
        controls[name] = process.stderr.strip()
    (output/'unit.c').write_text(run([bins/'nativeC', 'export', source, 'split_history', 'vive_split']))
    rust = os.environ['RUSTC']
    run([rust, '--edition=2021', '-O', HERE/'stock.rs', '-o', output/'rust'])
    for label, flags in [('release', ['-O3']), ('fatal', ['-O2', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        run([os.environ['CC'], *flags, '-std=c11', '-I', output, '-I', core/'runtime',
             HERE/'native.c', '-o', output/label])
    cases = list(histories())
    wire = ''.join(' '.join(map(str, case))+'\n' for case in cases)
    native, fatal, stock = [run([output/label], wire).splitlines() for label in ('release', 'fatal', 'rust')]
    refs = []
    probes = visits = pred_refusals = visit_refusals = setup_denials = 0
    with (output/'histories.tsv').open('w') as tape:
        for i, (case, a, b, expected) in enumerate(zip(cases, native, fatal, stock, strict=True)):
            assert a == b == expected, (case, a, b, expected)
            ok, _, _, calls, entries, *_ = map(int, expected.split())
            probes += calls
            visits += entries
            pred_refusals += calls >= case[6]
            visit_refusals += entries >= case[7]
            setup_denials += not ok
            row = ' '.join(map(str, case))+' '+expected
            print(row, file=tape)
            if i % 71 == 0 or case[-1] != MAX and i % 7 == 0:
                refs.append(row)
    reference = output/'reference.tsv'
    reference.write_text('\n'.join(refs)+'\n')
    run(['lean', '--run', HERE/'Reference.lean', source, reference])
    report = dict(source=run(['git', '-C', HERE, 'rev-parse', 'HEAD']).strip(), checked=checked,
                  issuer=run(['git','-C',core,'rev-parse','HEAD']).strip(),
                  rust=run([rust, '--version']).strip(), cases=len(cases), predicate_calls=probes,
                  visitor_calls=visits, predicate_refusals=pred_refusals, visitor_refusals=visit_refusals,
                  physical_setup_refusals=setup_denials, reference=len(refs), controls=controls)
    (output/'qualification.json').write_text(json.dumps(report, indent=2)+'\n')
    print(report)


if __name__ == '__main__':
    check(*map(Path, sys.argv[1:]))
