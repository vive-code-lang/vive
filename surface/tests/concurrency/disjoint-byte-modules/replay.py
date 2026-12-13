"""Replay imported byte workers and the independent Linux thread observer."""
import errno
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
WORKERS = HERE / 'partition.vive'
sys.path.insert(0, str(ROOT))
from surface.tools.native_frontend import request


def replay(rows, out):
    for row in rows['main_cases']:
        reply = request('run', path=WORKERS, entry='run', inputs=['hex:' + bytes(row['bytes']).hex(), *row['inputs']])
        ref = row['reference_expected']
        expected = {'status': 'ok' if ref['ok'] else 'err',
                    'result': ref['words'] if ref['ok'] else None, 'mutableBytes': [ref['bytes']]}
        if reply['observation'] != expected:
            raise ValueError((row['id'], expected, reply['observation']))

    actor = CORE / 'bench/concurrency'
    with (out / 'unit.c').open('wb') as stream:
        subprocess.run([CORE / '.lake/build/bin/nativeC', 'export', WORKERS, 'run', 'vive_pointer'],
                       check=True, stdout=stream)
    for opt in ('-O0', '-O2'):
        program = out / 'observe'
        subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', opt, '-pthread', '-Wl,--export-dynamic',
                        '-I', out, '-I', CORE / 'runtime', '-I', actor, actor / 'linux_launch_actor.c',
                        HERE / 'host.c', '-ldl', '-o', program], check=True)
        for policy, cases in (('admit', rows['main_cases']), ('refuse', rows['native_only'])):
            for row in cases:
                data = ','.join(map(str, row['bytes'])) or '-'
                got = json.loads(subprocess.check_output([program, policy, data, *map(str, row['inputs'])]))
                if got['child']['create_status'] == errno.EAGAIN:
                    got['child']['create_status'] = 'EAGAIN'
                if got != row['expected']:
                    raise ValueError((opt, row['id'], row['expected'], got))
    print("Matched both exits, final bytes and Linux thread lifecycle.")


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        replay(json.loads((HERE / 'CASES.json').read_text()), Path(directory))
