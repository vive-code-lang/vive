"""Compare the original cancellation counterexample and the scoped native entry."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('work', type=Path)
    parser.add_argument('mode', choices=('unmasked', 'protected'))
    parser.add_argument('--native', type=Path, default=CORE / '.lake/build/bin/nativeC')
    parser.add_argument('--clang', default='/usr/bin/clang-18')
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    rows = []

    def run(label, cmd):
        argv = list(map(str, cmd))
        with subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as child:
            try:
                out, err = child.communicate(timeout=30)
            except subprocess.TimeoutExpired:
                child.kill()
                child.communicate()
                raise
            rows.append({'label': label, 'pid': child.pid, 'argv': argv, 'exit': child.returncode})
        (args.work / 'commands.json').write_text(json.dumps(rows, indent=2) + '\n')
        (args.work / (label + '.err')).write_text(err)
        if child.returncode:
            raise RuntimeError((label, child.returncode, out, err))
        return out

    src = HERE / 'cancel.vive'
    if args.mode == 'unmasked':
        # Replay the original arm ordering of the historical counterexample.
        historical = args.work / 'historical.vive'
        historical.write_text(src.read_text().replace('parallel sibling | parked seed data',
                                                      'parallel parked seed data | sibling'))
        src = historical
    unit = args.work / 'cancel.c'
    unit.write_text(run('export', [args.native, 'export', src, 'cancel_root', 'vive_cancelled', '--trust-foreign-module', src]))
    if ('PTHREAD_CANCEL_DISABLE' in unit.read_text()) != (args.mode == 'protected'):
        raise RuntimeError('issuer does not match the requested cancellation policy')
    if args.mode == 'protected':
        copied = HERE / 'cancel-copy.vive'
        copy_unit = args.work / 'copy.c'
        copy_unit.write_text(run('export-copy', [args.native, 'export', copied, 'masked', 'vive_masked',
                                                '--trust-foreign-module', copied]))
        run('export-borrowed', [args.native, 'bind-rust', HERE / 'scalar-spawn.vive', args.work,
                                'spawn_empty', 'vive_borrowed'])
    for profile, opts in [('normal', ['-O2']), ('sanitized', ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        if args.mode == 'unmasked' and profile == 'sanitized':
            continue
        exe = args.work / profile
        run(profile + '-link', [args.clang, '-std=c11', *opts, '-pthread', '-include', HERE / 'audit.h',
                                '-I', CORE / 'runtime', unit, HERE / 'cancel_host.c', '-Wl,--wrap=pthread_join', '-o', exe])
        for who in ('parent', 'child', 'disabled'):
            label = profile + '-' + who
            out = run(label, [exe, args.mode, who])
            (args.work / (label + '.out')).write_text(out)
            print(profile, out.strip(), flush=True)
        if args.mode == 'protected':
            other = args.work / (profile + '-wrappers')
            run(profile + '-wrappers-link', [args.clang, '-std=c11', *opts, '-pthread', '-I', CORE / 'runtime',
                '-I', args.work, copy_unit, HERE / 'mask_host.c', CORE / 'runtime/runtime.c',
                '-Wl,--wrap=pthread_join', '-o', other])
            run(profile + '-wrappers', [other])
            print(profile, 'copied owner and borrowed join masked and prior states restored', flush=True)


if __name__ == '__main__':
    main()
