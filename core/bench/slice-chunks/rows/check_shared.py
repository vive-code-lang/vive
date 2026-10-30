"""Compare indexed rows, exact remainders and descriptor lifetimes against Rust 1.88."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MUTABLE = HERE.parent / 'mutable'
sys.path.insert(0, str(MUTABLE))
from check import MAX, run


def histories():
    for n in (0, 1, 3, 8, 13):
        intervals = {(0, n), (n, n), (1, n-1) if n >= 2 else (0, n), (n+1, n), (MAX, MAX)}
        for (first, end), width, reverse, index in product(
                sorted(intervals), (0, 1, 2, 3, 5, 8, 16), range(2), sorted({0, 1, n//2, n, MAX})):
            yield n, width, reverse, first, n, index, end, MAX
    for n, reverse, denial in product((0, 8), range(2), (0, 1)):
        yield n, 3, reverse, 0, n, 1, n, denial


def replay(issuer, out):
    out.mkdir()
    bins = issuer / '.lake/build/bin'
    source = HERE / 'shared.vive'
    checked = run([bins/'vive', 'check', source]).strip()
    (out/'unit.c').write_text(run([bins/'nativeC', 'export', source, 'chunk_history', 'vive_chunks']))
    rust = run([os.environ['RUSTC'], '--version']).strip()
    assert rust.startswith('rustc 1.88.0 ')
    run([os.environ['RUSTC'], '--edition=2021', '-O', HERE/'shared.rs', '-o', out/'rust'])
    for name, flags in [('release', ['-O3']), ('fatal', ['-O2', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        run([os.environ['CC'], *flags, '-std=c11', '-I', out, '-I', issuer/'runtime', MUTABLE/'native.c', '-o', out/name])
    cases = list(histories())
    tape = ''.join(' '.join(map(str, case))+'\n' for case in cases)
    results = [run([out/name], tape).splitlines() for name in ('rust','release','fatal')]
    refs = []
    with (out/'histories.tsv').open('w') as stream:
        for i, (case, stock, native, fatal) in enumerate(zip(cases, *results, strict=True)):
            assert stock == native == fatal, (case, stock, native, fatal)
            row = ' '.join(map(str, case))+' '+stock
            print(row, file=stream)
            if i%61 == 0 or case[-1] != MAX:
                refs.append(row)
    ref = out/'reference.tsv'
    ref.write_text('\n'.join(refs)+'\n')
    run(['lean','--run',MUTABLE/'Reference.lean',source,ref])
    rejections = {}
    for tool, args in [('vive',['check']), ('nativeC',['export'])]:
        argv = [bins/tool, *args, HERE/'crossed.vive']
        if tool == 'nativeC':
            argv += ['crossed', 'vive_crossed']
        trial = subprocess.run(argv,capture_output=True,text=True)
        assert trial.returncode == 1 and 'different view' in trial.stderr, trial.stderr
        rejections[tool] = trial.stderr.strip()
    result = dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),
                  issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(), checked=checked,
                  histories=len(cases), reference=len(refs), rust=rust, rejections=rejections)
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)


if __name__ == '__main__':
    replay(*map(Path,sys.argv[1:]))
