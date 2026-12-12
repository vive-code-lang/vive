# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Check the saved shared-call export, not Surface syntax. Linux, GDB, Clang, Lean 4.19."""
import argparse
import errno
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def run(args, *, env=None):
    p = subprocess.run(list(map(str, args)), env=env, text=True, capture_output=True, timeout=60)
    if p.returncode:
        raise RuntimeError(f'{args}: exit {p.returncode}\n{p.stdout}\n{p.stderr}')
    return p.stdout


def equal(label, actual, expected):
    if actual != expected:
        raise ValueError(f'{label}: expected {expected!r}, got {actual!r}')


def replace(text, old, new):
    equal('unique treatment site: ' + old, text.count(old), 1)
    return text.replace(old, new)


def oracle(size, deny, treatment):
    before = [(37 * i + 11) % 256 for i in range(size)]
    extent = max(0, size - 2)  # Exclude both guards INSIDE the public root.
    split = extent >= 2
    joined = split and not deny
    mid = extent // 2
    failed = joined and treatment == 'right-wrote'
    count = mid + 1 if failed else extent
    tape = [[i + 1, 1, i % 256 if treatment == 'narrow' else i, joined and i >= mid]
            for i in range(count)]
    after = before.copy()
    after[1:1+count] = [173] * count
    value = 256 if size < 2 else (173 if extent else 256) + before[0] + before[-1]
    launch = ([1, 1, 1, 1, 1, 0] if joined else [1, 0, 0, 0, 0, errno.EAGAIN] if split else [0]*6)
    return (dict(ok=not failed, outputs=[] if failed else [value], bytes=after),
            dict(ok=not failed, outputs=[777 if failed else value], bytes=after,
                 canaries=[165, 90], launch=launch), tape)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tools-core', required=True, type=Path)
    parser.add_argument('--lean', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--program', type=Path, default=HERE / 'emitted.vive',
                        help='actual shared or inline export; defaults to the archived shared export')
    parser.add_argument('--gdb', default='gdb')
    args = parser.parse_args()
    core = args.tools_core.resolve(strict=True)
    binary = core / '.lake/build/bin'
    actor = core / 'bench/concurrency'
    out = args.output.resolve()
    out.mkdir()
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join(str(core / p) for p in
           ('.lake/build/lib/lean', 'runtime/source_io/.lake/build/lib/lean'))}
    saved = args.program.read_text()
    sizes = [(n, False) for n in (0, 1, 2, 3, 4, 7, 261)] + [(n, True) for n in (2, 3, 7, 261)]
    treatments = [
        ('emitted', saved, sizes),
        ('narrow', replace(saved, 'add logical base offset', 'add logical base offset\n  and logical logical 255'), [(261, False)]),
        ('right-wrote', replace(saved, 'drop ignored', 'drop ignored\n  eq base 0 else failed'), [(7, False), (7, True)]),
    ]
    rows = []
    for name, text, cases in treatments:
        work = out / name
        work.mkdir()
        program = work / 'input.vive'
        program.write_text(text)
        run([binary / 'vive', 'check', program])
        unit = run([binary / 'nativeC', 'export', program, 'traverse', 'vive_traverse'])
        (work / 'unit.c').write_text(unit)
        visitor, = re.findall(r'\b(vv_p_\d+)\((?:VV_LITERAL)?\(vv_mutbytes\)\s*\{[^}]*\},\s*\w+,\s*&\w+\)', unit)
        inputs = work / 'cases.json'
        inputs.write_text(json.dumps([dict(size=n, deny=d) for n, d in cases]))
        ref = json.loads(run([args.lean, '--run', HERE / 'Reference.lean', program, inputs], env=env))
        for (n, d), row in zip(cases, ref, strict=True):
            equal((name, n, d, 'Reference'), row, oracle(n, d, name)[0])
        for opt in (0, 2):
            host = work / f'host-O{opt}'
            run([args.cc, '-std=c11', f'-O{opt}', '-g', '-pthread', '-Wl,--export-dynamic',
                 '-Werror=incompatible-pointer-types', '-I', actor, '-I', work, '-I', core / 'runtime',
                 actor / 'linux_launch_actor.c', HERE / 'host.c', '-ldl', '-o', host])
            for n, d in cases:
                cmd = [host, n, 'refuse' if d else 'admit']
                actual = json.loads(run(cmd))
                _, native, tape = oracle(n, d, name)
                equal((name, n, d, opt, 'native'), actual, native)
                row = dict(treatment=name, size=n, deny=d, opt=opt, launch=actual['launch'], outputs=actual['outputs'])
                if opt == 0:
                    dest = work / f'tape-{n}-{d}.json'
                    run([args.gdb, '--nx', '--batch', '--return-child-result', '-ex',
                         f'source {HERE / "observe.gdb.py"}', '--args', *cmd],
                        env={**os.environ, 'VIVE_VISITOR': visitor, 'VIVE_TAPE': str(dest)})
                    observed = sorted(json.loads(dest.read_text()))
                    equal((name, n, d, 'visitor entries'), observed, tape)
                    row['entries'] = len(observed)
                    row['wrong_indices'] = sum(offset - 1 != index for offset, _, index, _ in observed)
                rows.append(row)
    (out / 'observations.json').write_text(json.dumps(rows, indent=2) + '\n')
    print(f'{sum(len(cases) for _, _, cases in treatments)} Reference, {len(rows)} native, '
          f'{sum(r.get("entries", 0) for r in rows)} observed visitor entries')


if __name__ == '__main__':
    main()
