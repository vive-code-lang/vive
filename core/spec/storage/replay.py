"""Replay storage boundary cases using a built checkout and its pinned Lake."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

packet = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else packet.parents[2]
core = root / 'core'
bin_dir = core / '.lake/build/bin'
fixtures = packet.parent / 'examples'
scalar = fixtures / 'storage-table-arithmetic.vive'
byte_map = fixtures / 'storage-byte-map.vive'
family = fixtures / 'storage-layout-family.vive'
invalid = fixtures / 'storage-borrowed-division.vive'


def run(args, **kwargs):
    return subprocess.run(args, cwd=core, text=True, check=True, **kwargs)


run([bin_dir / 'vive', 'check-exe', scalar])
run([bin_dir / 'vive', 'check', byte_map])
result = json.loads(run([bin_dir / 'vive', 'run', scalar], capture_output=True).stdout)
assert result == {'status': 'ok', 'result': 44}, result
print(f'reference scalar: {result}', flush=True)
rejected = subprocess.run([bin_dir / 'vive', 'check', invalid], cwd=core, text=True, capture_output=True)
division_line = next(line for line, instruction in enumerate(invalid.read_text().splitlines(), 1)
                     if instruction.strip().startswith("divmod "))
expected = f"{invalid}:{division_line}: 'n' has a live read span or reference"
assert rejected.returncode == 1 and expected in rejected.stderr, rejected
print(rejected.stderr.strip(), flush=True)
run(['lake', 'env', 'lean', '--run', packet / 'Reference.lean', byte_map, family],
    env={**os.environ, 'VIVE_LIBRARY_ROOT': str(root)})

with tempfile.TemporaryDirectory(prefix='vive-spec-packet-') as temp:
    build = Path(temp)
    names = [(scalar, 'main', 'scalar'), (byte_map, 'convert', 'convert'),
             (byte_map, 'captured_inplace', 'captured_inplace'),
             (byte_map, 'captured_separate', 'captured_separate'),
             (byte_map, 'share', 'share'), (byte_map, 'read_pair', 'read_pair')]
    names.extend((family, name, name) for name in ('reorder_l_l', 'reorder_l_b', 'reorder_b_l', 'reorder_b_b'))
    sources = []
    for fixture, proc, name in names:
        source = build / (name + '.c')
        with source.open('w') as stream:
            run([bin_dir / 'nativeC', 'export', fixture, proc, 'vive_spec_' + name], stdout=stream)
        sources.append(source)
    exe = build / 'native'
    run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-I', core / 'runtime',
         packet / 'native.c', *sources, '-o', exe])
    run([exe])
