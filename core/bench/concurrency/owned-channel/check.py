"""Run the checked resource channel with real Clang/pthread execution and a forced launch refusal."""
import argparse
import json
import signal
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
WRAPS = ('vv_owned_channel_send', 'vv_owned_channel_receive', 'pthread_create', 'pthread_join')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('work', type=Path)
    parser.add_argument('--bin', type=Path, default=CORE / '.lake/build/bin')
    parser.add_argument('--stock', type=Path, help='existing Core compiler and source without parallel declarations')
    parser.add_argument('--clang', default='/usr/bin/clang-18')
    parser.add_argument('--kernel-refusal', action='store_true',
                        help='run a Linux subprocess whose real pthread_create must return EAGAIN')
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    source = args.stock.resolve() if args.stock else CORE
    library = source / 'std/owned_channel.vive'
    cases = source / 'bench/concurrency/owned-channel'
    history = []

    def run(label, cmd, expected=0, contains=None):
        argv = list(map(str, cmd))
        with subprocess.Popen(argv, cwd=CORE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as child:
            try:
                stdout, stderr = child.communicate(timeout=45)
            except subprocess.TimeoutExpired:
                child.kill()
                child.communicate()
                raise
            history.append({'label': label, 'argv': argv, 'pid': child.pid, 'exit': child.returncode})
        (args.work / 'commands.json').write_text(json.dumps(history, indent=2) + '\n')
        (args.work / (label + '.err')).write_text(stderr)
        if child.returncode != expected or (contains and contains not in stderr + stdout):
            raise RuntimeError((label, child.returncode, stdout[-500:], stderr[-1200:]))
        return stdout

    roots = [('ownership', 'probe'), ('ownership', 'receiver_gone')]
    if not args.stock:
        roots += [('join', 'exchange'), ('join', 'burst'), ('outcomes', 'outcomes'), ('nested', 'nested'), ('session', 'protocol')]
        roots += [('scalar-spawn', 'spawn_empty'), ('scalar-spawn', 'spawn_twice')]
    units = []
    for name, root in roots:
        unit = args.work / (root + '.c')
        command = [args.bin / 'nativeC', 'export', cases / (name + '.vive'), root, 'vive_' + root]
        if name not in ('outcomes', 'nested', 'scalar-spawn'):
            run(root + '-ungranted', command, 1, 'requires host trust')
            command += ['--trust-foreign-module', library]
        unit.write_text(run(root + '-export', command))
        units.append(unit)
    borrowed = cases.parent / 'joined-bytes'
    if not args.stock:
        run('borrowed-export', [args.bin / 'nativeC', 'export-many', borrowed / 'fill.vive', args.work,
                                'paint_split', 'vive_paint_split', 'read_split', 'vive_read_split',
                                'read_shared', 'vive_read_shared',
                                'joined_tail', 'vive_joined_tail', 'read_word_pair', 'vive_read_word_pair',
                                'read_and_paint', 'vive_read_and_paint'])
        vector = cases.parent / 'joined-scalar-views/vector.vive'
        (args.work / 'joined_vector.c').write_text(run('vector-export', [args.bin / 'nativeC', 'export',
            vector, 'joined_vector', 'vive_joined_vector']))
    for name, options in [('optimized', ['-O3']), ('sanitized', ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        exe = args.work / name
        cmd = [args.clang, '-std=c11', *options, '-pthread', '-I', CORE / 'runtime', '-include', HERE / 'audit.h']
        if args.stock:
            cmd += ['-DCHANNEL_STOCK']
        run(name + '-link', [*cmd, *units, CORE / 'runtime/owned_channel.c', HERE / 'host.c',
                             *['-Wl,--wrap=' + w for w in WRAPS], '-o', exe])
        observed = run(name + '-run', [exe])
        (args.work / (name + '.out')).write_text(observed)
        print(name, observed.strip(), flush=True)
        if not args.stock:
            run(name + '-join-failure', [exe, 'join-failure'], expected=-signal.SIGABRT,
                contains='injected pthread_join EINVAL')
            # LeakSanitizer needs a helper process after the test exits.
            if args.kernel_refusal and name == 'optimized':
                result = run(name + '-kernel-refusal', [exe, 'kernel-refusal'])
                (args.work / (name + '-kernel-refusal.out')).write_text(result)
                print(name, result.strip(), flush=True)
            instances = args.work / (name + '-instances')
            run(name + '-instances-link', [args.clang, '-std=c11', *options, '-pthread', '-I', CORE / 'runtime',
                 args.work / 'burst.c', CORE / 'runtime/owned_channel.c', HERE / 'instances.c',
                 '-Wl,--wrap=vv_owned_channel_send', '-Wl,--wrap=vv_owned_channel_receive', '-o', instances])
            both = run(name + '-instances-run', [instances])
            (args.work / (name + '-instances.out')).write_text(both)
            print(name, both.strip(), flush=True)
            fill = args.work / (name + '-borrowed')
            run(name + '-borrowed-link', [args.clang, '-std=c11', *options, '-pthread', '-I', CORE / 'runtime',
                args.work / 'vive_paint_split.c', args.work / 'vive_read_split.c', args.work / 'vive_joined_tail.c',
                args.work / 'vive_read_shared.c', args.work / 'vive_read_word_pair.c', args.work / 'vive_read_and_paint.c', args.work / 'joined_vector.c', borrowed / 'host.c',
                '-Wl,--wrap=pthread_create', '-o', fill])
            run(name + '-borrowed-run', [fill])


if __name__ == '__main__':
    main()
