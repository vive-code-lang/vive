"""Exercise two payload layouts over one capacity-one channel and its erased C descriptor."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('out', type=Path)
    parser.add_argument('--bin', type=Path, default=CORE / '.lake/build/bin')
    parser.add_argument('--clang', default='clang-18')
    parser.add_argument('--rustc', default='rustc')
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    rows = []

    def run(label, cmd, expected=0, detail=None):
        argv = list(map(str, cmd))
        with subprocess.Popen(argv, cwd=CORE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as child:
            try:
                stdout, stderr = child.communicate(timeout=45)
            except subprocess.TimeoutExpired:
                child.kill()
                child.communicate()
                raise
            rows.append([label, child.pid, child.returncode, argv])
        (out / 'commands.json').write_text(json.dumps(rows, indent=2) + '\n')
        (out / (label + '.err')).write_text(stderr)
        if child.returncode != expected or detail and detail not in stdout + stderr:
            raise RuntimeError((label, child.returncode, stdout[-400:], stderr[-1200:]))
        return stdout

    source = HERE / 'client.vive'
    channel = CORE / 'std/owned_channel.vive'
    cursor = HERE.parent / 'mobile-buffer/cursor.vive'
    run('source', [args.bin / 'vive', 'check', source])
    base = source.read_text().replace('../../../std/buffer_session.vive',
        os.path.relpath(CORE / 'std/buffer_session.vive', out)).replace('../mobile-buffer/cursor.vive',
        os.path.relpath(cursor, out))
    variants = [
        ('wrong-send-layout', 'session_send<Body,CursorPacket,SessionEnd>', 'session_send<Body,word,SessionEnd>', 'expected'),
        ('wrong-receive-layout', 'session_receive<Body,CursorPacket,SessionEnd>', 'session_receive<Body,word,SessionEnd>', 'expected'),
        ('retired-sender', 'session_send<Body,CursorPacket,SessionEnd> mid b', 'session_send<Body,CursorPacket,SessionEnd> tx b', 'expected'),
        ('early-finish', 'session_abort_receiver<Tail> peer', 'session_finish_receiver peer', 'expected'),
        ('affine-body', 'record CursorPacket cursor:', 'resource CursorPacket cursor:', "call 'session_send': 'CursorPacket' is not mobile"),
    ]
    for name, old, replacement, diagnostic in variants:
        assert old in base
        variant = out / (name + '.vive')
        variant.write_text(base.replace(old, replacement))
        run(name, [args.bin / 'vive', 'check', variant], 1, diagnostic)
    variant = out / 'forge.vive'
    variant.write_text(base + '\nproc forge in id:word tx?:WireSender<Tail> ok tx err id\n  pack tx id\n  return ok\nend\n')
    run('forge', [args.bin / 'vive', 'check', variant], 1, 'private to its module')

    units = []
    for root in ('typed_wire', 'typed_wire_closed'):
        cmd = [args.bin / 'nativeC', 'export', source, root, 'vive_' + root]
        for name, grant in [('own', source), ('wire', channel), ('cursor', cursor)]:
            run(root + '-' + name, [*cmd, '--trust-foreign-module', grant], 1, 'requires host trust')
        unit = out / (root + '.c')
        unit.write_text(run(root, [*cmd, '--trust-foreign-module', channel, '--trust-foreign-module', cursor]))
        units.append(unit)

    fixture = HERE.parent / 'mobile-buffer/rust-cursor'
    archive = out / 'libcursor.a'
    run('rust', [args.rustc, '--edition=2021', '--crate-type=staticlib', '-C', 'panic=abort', '-C', 'opt-level=2',
                 fixture / 'cursor.rs', '-o', archive])
    wrap = ('vv_owned_channel_send', 'vv_owned_channel_receive', 'rf_cursor_open', 'rf_cursor_next', 'rf_cursor_close')
    for label, opts in [('optimized', ['-O3']),
                        ('sanitized', ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        exe = out / label
        run(label + '-link', [args.clang, '-std=c11', '-pthread', *opts, '-I', CORE / 'runtime', '-I', fixture,
            '-include', HERE.parent / 'owned-channel/audit.h', *units, HERE / 'host.c', CORE / 'runtime/owned_channel.c',
            archive, '-ldl', '-lm', *['-Wl,--wrap=' + name for name in wrap], '-o', exe])
        result = run(label, [exe])
        (out / (label + '.out')).write_text(result)
        print(label, result.strip(), flush=True)


if __name__ == '__main__':
    main()
