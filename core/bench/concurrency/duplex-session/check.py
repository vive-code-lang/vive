#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    parser = argparse.ArgumentParser(description='Exercise a checked two-direction session with the Rust cursor fixture.')
    parser.add_argument('out', type=Path)
    parser.add_argument('--bin', type=Path, default=CORE / '.lake/build/bin')
    parser.add_argument('--clang', default='clang-18')
    parser.add_argument('--rustc', default='rustc')
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    commands = []

    def run(name, argv, status=0, diagnostic=''):
        argv = list(map(str, argv))
        result = subprocess.run(argv, cwd=CORE, capture_output=True, text=True, timeout=45)
        commands.append({'case': name, 'argv': argv, 'returncode': result.returncode})
        (out / 'commands.json').write_text(json.dumps(commands, indent=2) + '\n')
        (out / (name + '.err')).write_text(result.stderr)
        if result.returncode != status or diagnostic not in result.stdout + result.stderr:
            raise RuntimeError((name, result.returncode, result.stdout[-400:], result.stderr[-1500:]))
        return result.stdout

    client = HERE / 'client.vive'
    library = CORE / 'std/duplex_session.vive'
    cursor = HERE.parent / 'mobile-buffer/cursor.vive'
    channel = CORE / 'std/owned_channel.vive'
    run('library', [args.bin / 'vive', 'check', library])
    run('client', [args.bin / 'vive', 'check', client])
    source = client.read_text().replace('import std.buffer_session (',
                                        'import std.buffer_session (SessionSender, SessionReceiver, ')
    source = source.replace('../mobile-buffer/cursor.vive', os.path.relpath(cursor, out))
    cases = [('wrong-tag', source.replace('dialog_send<Request,DbCursor,DialogReceive<DialogEnd>',
                                         'dialog_send<Reply,DbCursor,DialogReceive<DialogEnd>'), "'client': expected")]
    invalid_clients = [
        ('wrong-direction', "'p': expected", """
proc bad in p:Service msg:SessionMessage<Request,DbCursor> wait:word n?:Waiting ok wait n err =
  call dialog_send<Request,DbCursor,DialogReceive<DialogEnd>,SessionEnd,Replies> p msg wait n ?
  return ok
end
"""),
        ('early-finish', "'p': expected", """
proc bad in p:Client d?:DialogDrain<SessionEnd> ok d err p
  call dialog_finish p d ?
  return ok
end
"""),
        ('forge-plan', 'private to its module', """
proc bad in plan?:Plan ok plan err -
  pack plan
  return ok
end
"""),
        ('cross-pair', 'private to its module', """
proc bad in tx:SessionSender<Requests> rx:SessionReceiver<Replies> p?:Client ok p err =
  pack p tx rx
  return ok
end
"""),
        ('drain-send', "'p': expected", """
proc bad in p:DialogDrain<Requests> msg:SessionMessage<Request,DbCursor> wait:word n?:Waiting ok wait n err =
  call dialog_send<Request,DbCursor,DialogReceive<DialogEnd>,SessionEnd,Replies> p msg wait n ?
  return ok
end
"""),
        ('discard-drain', 'has no implicit disposer', """
proc bad in drain:DialogDrain<Replies> ok - err drain
  drop drain
  return ok
end
"""),
        ('lose-refused-message', "'reply' must be vacant", """
proc bad in p:Replier reply:SessionMessage<Reply,DbCursor> wait:word done?:Done ok wait done err p wait
  call dialog_send<Reply,DbCursor,DialogEnd,SessionEnd,SessionEnd> p reply wait done else cut
  return ok
cut:
  return err
end
"""),
        ('affine-payload', "dialog_send': 'Local' is not mobile", """
resource Local handle:word
type Affine = SessionNext<Request,Local,SessionEnd>
proc bad in p:DialogPeer<DialogSend<DialogEnd>,Affine,SessionEnd> msg:SessionMessage<Request,Local> wait:word n?:Done ok wait n err =
  call dialog_send<Request,Local,DialogEnd,SessionEnd,SessionEnd> p msg wait n ?
  return ok
end
"""),
    ]
    cases.extend((name, source + client, diagnostic) for name, diagnostic, client in invalid_clients)
    for name, variant, diagnostic in cases:
        path = out / f'{name}.vive'
        path.write_text(variant)
        run(name, [args.bin / 'vive', 'check', path], 1, diagnostic)

    units = []
    for root in ('dialog_roundtrip', 'dialog_ordered'):
        cmd = [args.bin / 'nativeC', 'export', client, root, 'vive_' + root]
        for name, grant in [('dialog-only', library), ('channel-only', channel), ('cursor-only', cursor)]:
            run(root + '-' + name, [*cmd, '--trust-foreign-module', grant], 1, 'requires host trust')
        unit = out / (root + '.c')
        unit.write_text(run(root, [*cmd, '--trust-foreign-module', channel, '--trust-foreign-module', cursor]))
        units.append(unit)
    fixture = HERE.parent / 'mobile-buffer/rust-cursor'
    archive = out / 'libcursor.a'
    run('rust', [args.rustc, '--edition=2021', '--crate-type=staticlib', '-C', 'panic=abort', '-C',
                 'opt-level=2', fixture / 'cursor.rs', '-o', archive])
    wrapped = ['vv_owned_channel_' + name for name in ('new', 'send', 'receive', 'end_send', 'end_receive')]
    wrapped += ['rf_cursor_open', 'rf_cursor_next', 'rf_cursor_close', 'pthread_create']
    for profile, flags in [('optimized', ['-O3']), ('sanitized', ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        exe = out / profile
        run(profile + '-link', [args.clang, '-std=c11', '-pthread', *flags, '-I', CORE / 'runtime', '-I', fixture,
            '-include', HERE.parent / 'owned-channel/audit.h', *units, HERE / 'host.c', CORE / 'runtime/owned_channel.c',
            archive, '-ldl', '-lm', *['-Wl,--wrap=' + name for name in wrapped], '-o', exe])
        observed = run(profile, [exe])
        (out / (profile + '.out')).write_text(observed)
        print(profile, observed.strip(), flush=True)


if __name__ == '__main__':
    main()
