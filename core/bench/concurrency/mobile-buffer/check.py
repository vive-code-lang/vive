"""Compile a generic channel and observe real FD custody on both native worker exits."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    p = argparse.ArgumentParser()
    p.add_argument('work', type=Path)
    p.add_argument('--native', type=Path, default=CORE / '.lake/build/bin/nativeC')
    p.add_argument('--clang', default='/usr/bin/clang-18')
    p.add_argument('--cursor-fixture', nargs='?', const=HERE / 'rust-cursor', type=Path,
                   help='also run the Rust Box<Cursor> fixture, optionally from an external source directory')
    p.add_argument('--rustc', default='rustc')
    args = p.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    rows = []

    def run(label, argv, expected=0, contains=None):
        cmd = list(map(str, argv))
        with subprocess.Popen(cmd, cwd=CORE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as child:
            try:
                out, err = child.communicate(timeout=45)
            except subprocess.TimeoutExpired:
                child.kill(); child.communicate(); raise
            rows.append([label, child.pid, child.returncode, cmd])
        (args.work / 'commands.json').write_text(json.dumps(rows, indent=2) + '\n')
        (args.work / (label + '.err')).write_text(err)
        if child.returncode != expected or contains and contains not in out + err:
            raise RuntimeError((label, child.returncode, out[-500:], err[-1500:]))
        return out

    channel, files, client = CORE / 'std/owned_channel.vive', HERE / 'files.vive', HERE / 'client.vive'
    units = []
    for root, symbol in [('files', 'vive_files'), ('closed_peer', 'vive_closed_file')]:
        base = [args.native, 'export', client, root, symbol]
        for name, one in [('channel', channel), ('files', files), ('client', client)]:
            run(root + '-only-' + name, [*base, '--trust-foreign-module', one], 1, 'requires host trust')
        c = args.work / (root + '.c')
        c.write_text(run(root + '-export', [*base, '--trust-foreign-module', channel, '--trust-foreign-module', files]))
        units.append(c)
    scalar = args.work / 'scalar-workers.c'
    scalar.write_text(run('scalar-workers-export', [args.native, 'export', HERE / 'scalars.vive',
        'scalar_workers', 'vive_scalar_workers']))
    units.append(scalar)
    cursor_units = []
    if args.cursor_fixture:
        fixture = args.cursor_fixture.resolve()
        archive = args.work / 'librf_cursor.a'
        run('rust-fixture', [args.rustc, '--edition=2021', '--crate-type=staticlib', '-C', 'panic=abort',
            '-C', 'opt-level=2', fixture / 'cursor.rs', '-o', archive])
        original = args.work / 'original-c-to-rust'
        run('original-link', [args.clang, '-O3', fixture / 'caller.c', archive, '-lpthread', '-ldl', '-lm', '-o', original])
        baseline = run('original-run', [original])
        (args.work / 'original.out').write_text(baseline)
        print('original', baseline.strip(), flush=True)
        cursor = HERE / 'cursor.vive'
        for source, root, symbol in [('mixed.vive', 'mixed', 'vive_mixed'),
                                     ('cursor-client.vive', 'closed_cursor', 'vive_closed_cursor')]:
            base = [args.native, 'export', HERE / source, root, symbol]
            for name, origin in [('cursor', cursor), ('channel', channel)]:
                run(root + '-only-' + name, [*base, '--trust-foreign-module', origin], 1, 'requires host trust')
            c = args.work / (root + '.c')
            c.write_text(run(root + '-export', [*base, '--trust-foreign-module', cursor, '--trust-foreign-module', channel]))
            cursor_units.append(c)
    for name, opts in [('optimized', ['-O3']), ('sanitized', ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        exe = args.work / name
        run(name + '-link', [args.clang, '-std=c11', '-Werror=int-conversion', '-Werror=incompatible-pointer-types',
            '-pthread', *opts, '-I', CORE / 'runtime', '-include',
            HERE.parent / 'owned-channel/audit.h', *units, HERE / 'host.c', CORE / 'runtime/owned_channel.c',
            *['-Wl,--wrap=' + w for w in ('vv_owned_channel_send', 'vv_owned_channel_receive', 'pthread_create', 'pthread_join')], '-o', exe])
        out = run(name + '-run', [exe]); (args.work / (name + '.out')).write_text(out)
        print(name, out.strip(), flush=True)
        if cursor_units:
            exe = args.work / (name + '-cursor')
            symbols = ('rf_cursor_open', 'rf_cursor_next', 'rf_cursor_close', 'vv_owned_channel_send',
                       'vv_owned_channel_receive', 'pthread_create', 'pthread_join')
            run(name + '-cursor-link', [args.clang, '-std=c11', '-pthread', *opts, '-I', CORE / 'runtime',
                '-I', fixture, '-include', HERE.parent / 'owned-channel/audit.h', *cursor_units,
                HERE / 'cursor_host.c', CORE / 'runtime/owned_channel.c', archive, '-ldl', '-lm',
                *['-Wl,--wrap=' + w for w in symbols], '-o', exe])
            out = run(name + '-cursor-run', [exe])
            (args.work / (name + '-cursor.out')).write_text(out)
            print(name, out.strip(), flush=True)


if __name__ == '__main__':
    main()
