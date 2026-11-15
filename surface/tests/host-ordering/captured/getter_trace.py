"""Compare observable host getter order through each real generated Rust binding."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ORDERING = HERE.parent
ROOT = ORDERING.parents[2]
sys.path.insert(0, str(ROOT))
host = importlib.import_module('surface.tests.host-ordering.run_native')

ORDER, INDEX = 'order.conditions', 'index.fields'
PATH, NAME, LEFT_DESC, RIGHT_DESC = 'condition.fields', 'indexfield.name', 'condition.desc', 'indexfield.desc'
EMPTY, MISMATCH, THREE = 'empty-order-nonempty-index', 'first-name-missing', 'three-field-uniform-forward'
ROOTS = [ORDER, INDEX]
DIRECT_NAME = [ORDER, PATH, ORDER, PATH, INDEX, NAME]
DIRECT_DIR = [ORDER, LEFT_DESC, INDEX, RIGHT_DESC]
NESTED_NAME = [PATH, PATH, NAME]
NESTED_DIR = [LEFT_DESC, RIGHT_DESC]
TRACES = {
    'direct': {EMPTY: [ORDER], MISMATCH: ROOTS + DIRECT_NAME, THREE: ROOTS + (DIRECT_NAME + DIRECT_DIR) * 3},
    'captured': {EMPTY: ROOTS, MISMATCH: ROOTS + NESTED_NAME, THREE: ROOTS + (NESTED_NAME + NESTED_DIR) * 3},
}


def observe(out, source, rows, calls, lake, clang, rustc):
    out.mkdir()
    program = out / 'ordering.vive'
    subprocess.run([ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', calls,
                    '--core-library', ORDERING / 'algorithm/provider.vive', '--core-query', 'compiled',
                    '--lake', lake, '--output', program], check=True)
    subprocess.run([ROOT / 'core/.lake/build/bin/nativeC', 'bind-rust', program, out,
                    'surface_export', 'vive_order_trace'], check=True)
    (out / 'getter_trace.rs').write_bytes((HERE / 'getter_trace.rs').read_bytes())
    inputs = [f'    observe({json.dumps(row["id"])}, {host.rust_order(row["order"])}, {host.rust_index(row["index"])});'
              for row in rows]
    (out / 'inputs.rs').write_text('{\n' + '\n'.join(inputs) + '\n}\n')
    worker, executable = out / 'worker.o', out / 'observe'
    subprocess.run([clang, '-std=c11', '-O2', '-fexceptions', '-I', ROOT / 'core/runtime',
                    '-c', out / 'vive_order_trace.c', '-o', worker], check=True)
    subprocess.run([rustc, '--edition=2021', '-C', 'opt-level=2', out / 'getter_trace.rs',
                    '-C', f'link-arg={worker}', '-o', executable], check=True)
    result = subprocess.run([executable], stdout=subprocess.PIPE, text=True, check=True)
    observations = {}
    for row, line in zip(rows, result.stdout.splitlines(), strict=True):
        name, tag, code, trace = line.split('\t')
        if name != row['id'] or (int(tag), int(code)) != (int(row['expected']['ok']), row['expected']['code']):
            raise ValueError(f'{row["id"]}: generated Rust call returned {name, tag, code}')
        observations[name] = trace.split(',')
    return observations


def replay(out, lake, clang, rustc):
    corpus = json.loads((ORDERING / 'behavior.json').read_text())['cases']
    by_id = {row['id']: row for row in corpus}
    rows = [by_id[n] for n in (EMPTY, MISMATCH, THREE)]
    policies = {'direct': ORDERING / 'fields/candidate.vive', 'captured': HERE / 'candidate.vive'}
    products = {}
    for policy, source in policies.items():
        for calls in ('inline', 'shared'):
            actual = observe(out / f'{policy}-{calls}', source, rows, calls, lake, clang, rustc)
            if actual != TRACES[policy]:
                raise ValueError(f'{policy}/{calls}: getter order changed: {actual}')
            products[f'{policy}-{calls}'] = actual

    # Swap just the capture declarations. The returned tuple remains the same
    # on the stable host, while the actual early-empty callback order reverses.
    source = policies['captured'].read_text()
    captures = ['    view conditions := order.conditions;','    view fields := index.fields;']
    altered = out / 'reversed.vive'
    altered.write_text(source.replace('\n'.join(captures), '\n'.join(reversed(captures)), 1))
    changed = observe(out / 'reversed-captures', altered, rows[:1], 'inline', lake, clang, rustc)
    if changed[EMPTY] != [INDEX, ORDER]:
        raise ValueError(f'capture-order control: {changed}')
    products['reversed-empty'] = changed
    print(json.dumps(products))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default=os.environ.get('LAKE', 'lake'))
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    parser.add_argument('--rustc', default=os.environ.get('RUSTC', 'rustc'))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        replay(Path(directory), args.lake, args.cc, args.rustc)
