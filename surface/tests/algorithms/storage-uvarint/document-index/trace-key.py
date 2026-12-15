"""Exercise the installed port's unmodified Rust key binding with a counted native entry (Linux x86-64)."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]


def lines(args):
    return subprocess.check_output(args, text=True).splitlines()


def replay(work, port, compiler, cc):
    if platform.system() != 'Linux' or platform.machine() != 'x86_64':
        raise ValueError('trace-worker.gdb requires the x86-64 System V ABI on Linux')
    source = port / 'ports/defradb/doc_index_key'
    program = source / 'key.vive'
    unit, obj, client = [work / s for s in ('worker.c', 'worker.o', 'client')]
    with unit.open('wb') as out:
        subprocess.run([compiler, 'export', program, 'doc_index_key', 'vive_doc_index_key'], stdout=out, check=True)
    subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-I', ROOT / 'core/runtime', '-c', unit, '-o', obj], check=True)
    subprocess.run(['rustc', '--edition=2021', '-O', HERE / 'trace-client.rs', '-o', client,
                    '-C', f'link-arg={obj}'], env={**os.environ, 'VIVE_KEY_BINDING': str(source / 'binding.rs')}, check=True)
    packet = json.loads((HERE / 'keys.json').read_bytes())
    for rows in ([], packet):
        args = [f"{r['id']}:{'alias' if r['alias'] else 'primary'}" for r in rows]
        expected = ['VIVE_KEY_BYTES ' + r['key'] for r in rows]
        direct = lines([client, *args])
        if direct != expected:
            raise ValueError(('uninstrumented outputs', direct, expected))
        observed = lines(['gdb', '-nx', '-nh', '-batch', '-iex', 'set auto-load off', '-x', HERE / 'trace-worker.gdb',
                          '--args', client, *args])
        actual = [line for line in observed if line.startswith('VIVE_KEY_')]
        expected_trace = []
        for row, result in zip(rows, expected, strict=True):
            expected_trace.extend([f"VIVE_KEY_ENTRY {row['id']} {int(row['alias'])}", result])
        expected_trace.append(f'VIVE_KEY_FINISH {len(rows)} 0')
        if actual != expected_trace:
            raise ValueError(('instrumented history', actual, expected_trace))
        print(f'{len(rows)} requests, {len(rows)} observed native entries, outputs match uninstrumented execution')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('port', type=Path, help='Vive DefraDB port used by the installer')
    parser.add_argument('--compiler', type=Path, required=True, help='Core native exporter for this source edition')
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-key-call-') as directory:
        replay(Path(directory), args.port.resolve(strict=True), args.compiler.resolve(strict=True), args.cc)
