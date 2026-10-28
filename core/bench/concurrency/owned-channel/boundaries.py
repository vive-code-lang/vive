"""Check host exposure, embedded names, and the original System/storage split at this change."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('work', type=Path)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--bin', type=Path, default=CORE / '.lake/build/bin')
    parser.add_argument('--clang', default='/usr/bin/clang-18')
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    history = []

    def run(label, argv, expected=0, detail=None):
        command = list(map(str, argv))
        with subprocess.Popen(command, cwd=CORE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            out, err = child.communicate(timeout=60)
            history.append([label, child.pid, child.returncode, command])
        (args.work / 'commands.json').write_text(json.dumps(history, indent=2) + '\n')
        (args.work / (label + '.err')).write_bytes(err)
        if child.returncode != expected or detail and detail.encode() not in err:
            raise RuntimeError((label, child.returncode, err[-1200:]))
        return out

    mixed = args.work / 'mixed.vive'
    mixed.write_text('import storage\nimport channel\nproc main in - ok - err -\n  return ok\nend\n')
    run('old-mixed', [args.stock / 'vive', 'check', mixed], 1, 'relative .vive import')
    run('old-new-instruction', [args.stock / 'vive', 'check', HERE / 'outcomes.vive'], 1, 'unknown or malformed instruction')
    run('new-instruction', [args.bin / 'vive', 'check', HERE / 'outcomes.vive'])
    legacy = CORE / 'bench/native/channel-stream.vive'
    scalar = CORE / 'bench/scalar-inputs/foreign.vive'
    old_buffer = CORE / 'bench/foreign/owned-buffer/read.vive'
    for name, params in [('legacy', [legacy]),
                         ('scalar', ['export', scalar, 'foreign_inputs', 'vive_control', '--trust-foreign-module', scalar]),
                         ('buffer', ['export', old_buffer, 'probe', 'vive_control', '--trust-foreign-module', old_buffer])]:
        stock = run(name + '-stock', [args.stock / 'nativeC', *params])
        candidate = run(name + '-current', [args.bin / 'nativeC', *params])
        assert stock == candidate, name
        (args.work / (name + '.c')).write_bytes(candidate)

    own = args.work / 'own.vive'
    relative = os.path.relpath(HERE / 'outcomes.vive', args.work)
    own.write_text(f'import {relative}\nrecord Holder word:word\nproc holder in h:Holder ok = err =\n  return ok\nend\n')
    api, metadata = args.work / 'own.api', args.work / 'host.types'
    api.write_text('type Holder holder h\nmethod Holder outcomes outcomes -\n'); metadata.write_text('')
    run('owning-handoff', [args.bin / 'nativeOwn', own, api, metadata, args.work / 'owning'], 1, 'host cancellation custody')

    local = args.work / 'local.c'
    local.write_bytes(run('embedded', [args.bin / 'nativeC', 'export-local', HERE / 'outcomes.vive',
                          'outcomes', 'vive_left', '--from', HERE / 'nested.vive', 'nested', 'vive_right']))
    main_c = args.work / 'main.c'
    main_c.write_text('#include "local.c"\nint main(void) { uint64_t a, b; '
                      'return !(vive_left(1, 0, &a) && a == 1 && vive_right(0, 1, 713, &b) && b == 2); }\n')
    exe = args.work / 'embedded'
    run('embedded-link', [args.clang, '-O3', '-pthread', '-I', CORE / 'runtime', main_c, '-o', exe])
    run('embedded-run', [exe])
    print('3 existing C exports literal, 2 embedded joined roots linked/executed, owning handoff refused; original mixed import and parallel refused')


if __name__ == '__main__':
    main()
