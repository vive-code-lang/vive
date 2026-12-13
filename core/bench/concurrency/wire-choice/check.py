"""Compile and run the source-level choice with a Rust-owned cursor."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    p = argparse.ArgumentParser()
    p.add_argument('out', type=Path)
    p.add_argument('--bin', type=Path, default=CORE / '.lake/build/bin')
    p.add_argument('--clang', default='clang-18')
    p.add_argument('--rustc', default='rustc')
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    commands = []

    def run(name, argv, expected=0, diagnostic=''):
        argv = list(map(str, argv))
        result = subprocess.run(argv, cwd=CORE, capture_output=True, text=True, timeout=45)
        for stream, value in [('out', result.stdout), ('err', result.stderr)]:
            (out / (name + '.' + stream)).write_text(value)
        commands.append({'case':name, 'argv':argv, 'returncode':result.returncode})
        (out / 'commands.json').write_text(json.dumps(commands, indent=2) + '\n')
        if result.returncode != expected or diagnostic not in result.stdout + result.stderr:
            raise RuntimeError((name, result.returncode, result.stdout[-200:], result.stderr[-1000:]))
        return result.stdout

    source = HERE / 'grant.vive'
    channel = CORE / 'std/owned_channel.vive'
    cursor = HERE.parent / 'mobile-buffer/cursor.vive'
    run('client', [args.bin / 'vive', 'check', source])
    prelude = (f'import "{os.path.relpath(source, out)}" (Granted, Grant, Decision)\n'
               f'import "{os.path.relpath(cursor, out)}" (DbCursor)\n'
               'import std.owned_channel (WireEnd, WireOffered, WireReceiver, WireSender, '
               'wire_offer, wire_receive, wire_send)\n')
    invalid = {
        'forge-offer': ('private to its module', """
proc bad in id:word bit:word o?:WireOffered<Grant,WireEnd> ok o err =
  pack o id bit
  return ok
end
"""),
        'drop-offer': ('has no implicit disposer', """
proc bad in o:WireOffered<Grant,WireEnd> ok - err o
  drop o
  return ok
end
"""),
        'receive-before-offer': ("'rx': expected", """
proc bad in rx:WireReceiver<Decision> wait:word next?:WireReceiver<WireEnd> b?:buffer<DbCursor> ok wait next b err =
  call wire_receive<Granted,DbCursor,WireEnd> rx wait next b ?
  return ok
end
"""),
        'poll-as-no-transfer': ('WireReceiver', """
proc bad in rx:WireReceiver<Decision> w:word o?:WireOffered<Grant,WireEnd> none?:WireReceiver<WireEnd> ok w o err w none
  call wire_offer<Grant,WireEnd> rx w o else unavailable
  return ok
unavailable:
  move none rx
  return err
end
"""),
        'lose-unsent-owner': ("'b' must be vacant", """
proc bad in tx:WireSender<Grant> b:buffer<DbCursor> w:word n?:WireSender<WireEnd> ok w n err tx w
  call wire_send<Granted,DbCursor,WireEnd> tx b w n else unavailable
  return ok
unavailable:
  return err
end
"""),
    }
    for name, (reason, code) in invalid.items():
        f = out / (name + '.vive')
        f.write_text(prelude + code)
        run(name, [args.bin / 'vive', 'check', f], 1, reason)

    units = []
    for root in ('branch_run', 'branch_cut', 'branch_nested'):
        cmd = [args.bin / 'nativeC', 'export', source, root, 'vive_' + root]
        run(root + '-untrusted', cmd, 1, 'requires host trust')
        if root == 'branch_run':
            run(root + '-channel-only', [*cmd, '--trust-foreign-module', channel], 1, 'requires host trust')
        f = out / (root + '.c')
        f.write_text(run(root, [*cmd, '--trust-foreign-module', channel, '--trust-foreign-module', cursor]))
        units.append(f)

    rust = HERE.parent / 'mobile-buffer/rust-cursor'
    lib = out / 'libcursor.a'
    run('rust', [args.rustc, '--edition=2021', '--crate-type=staticlib', '-C', 'panic=abort',
                 '-C', 'opt-level=2', rust / 'cursor.rs', '-o', lib])
    wraps = ['vv_owned_channel_' + s for s in ('select', 'offer', 'send', 'receive')]
    wraps += ['rf_cursor_open', 'rf_cursor_close']
    for profile, flags in [('optimized', ['-O3']), ('sanitized', ['-O1', '-fsanitize=address,undefined',
                                                                  '-fno-sanitize-recover=all'])]:
        exe = out / profile
        run(profile + '-link', [args.clang, '-std=c11', '-pthread', *flags, '-I', CORE / 'runtime',
            '-I', rust, *units, HERE / 'host.c', CORE / 'runtime/owned_channel.c', lib, '-ldl', '-lm',
            *['-Wl,--wrap=' + symbol for symbol in wraps], '-o', exe])
        print(profile, run(profile, [exe]).strip(), flush=True)


if __name__ == '__main__':
    main()
