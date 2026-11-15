"""Exercise the one-head subset of the DefraDB walker and its Surface client."""
import argparse
import csv
import ctypes as c
import json
import os
import subprocess
import sys
import tempfile
from collections import Counter
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / 'ports/defradb/dag_history'))
from history import Byte, Word, View, OutWord, buffer, words
from oracle import encode, inputs, observe, result_words


def run(command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          check=True).stdout


def build(program, entry, symbol, directory, cc):
    source = directory / 'worker.c'
    library = directory / 'worker.so'
    source.write_text(run([CORE / '.lake/build/bin/nativeC', 'export', program, entry, symbol]))
    run([cc, '-O2', '-shared', '-fPIC', '-I', CORE / 'runtime', source, '-o', library])
    return getattr(c.CDLL(str(library)), symbol)


def histories():
    with (HERE / 'histories.tsv').open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))


def reference(program, lake):
    cases = histories()
    tape = [','.join(row[key] for key in ('parents','availability','root','depth','fuel'))
            + '/-1' for row in cases]
    reader = ROOT / 'surface/tests/collections/vector/Reference.lean'
    lines = run([lake, 'env', 'lean', '--run', reader, program, *tape], CORE).splitlines()
    for row, line in zip(cases, lines, strict=True):
        actual = json.loads(line)
        expected = [int(row['tag']), int(row['value'])]
        if (actual['status'], actual['words'], actual['elements_held'], actual['fault']) != (
                'returned', expected, 0, None):
            raise ValueError(f'{row["history"]}: {actual}, expected {expected}, zero held')
    return len(cases)


ORDER_SENTINEL = 0xa5a5a5a5a5a5a5a5


def check_port(arguments, returned, reason, count, problem, storage, expected):
    fault, node, sequence = expected
    if not returned or (reason, count, problem) != (fault, len(sequence), node):
        raise ValueError(f'Core port {arguments}: {returned, reason, count, problem}, expected {expected}')
    wanted = sequence + [ORDER_SENTINEL] * (len(storage) - len(sequence))
    if list(storage) != wanted:
        raise ValueError(f'Core port {arguments}: order storage {list(storage)}, expected {wanted}')


def compare(stock, clients):
    stock.argtypes = View * 3 + [Word] * 3 + View * 3 + [OutWord] * 3
    stock.restype = c.c_bool
    for fn in clients.values():
        fn.argtypes = [Word] * 5 + [OutWord] * 2
        fn.restype = c.c_bool
    status, count, problem, tag, value = (Word() for _ in range(5))
    marks, stack, order = (Byte * 3)(), (Byte * 48)(), (Word * 3)()
    order_bytes = c.cast(order, c.POINTER(Byte))
    counts = Counter()
    for parents, availability in inputs():
        offsets, edges = [0], []
        for parent in parents:
            if parent != 3:
                edges.append(parent)
            offsets.append(len(edges))
        av, offsets, edges = buffer(bytes(availability)), words(offsets), words(edges)
        graph, states = encode(parents, 4), encode(availability, 3)
        for root, depth, fuel in product(range(3), range(4), range(7)):
            arguments = graph, states, root, depth, fuel
            port_result = observe(parents, availability, root, depth, fuel)
            fault, _, sequence = port_result
            expected = result_words(fault, sequence)
            order[:] = [ORDER_SENTINEL] * len(order)
            ok = stock(av, len(av), offsets, len(offsets), edges, len(edges),
                       root, depth, fuel, marks, len(marks), stack, len(stack),
                       order_bytes, c.sizeof(order), c.byref(status), c.byref(count), c.byref(problem))
            check_port(arguments, ok, status.value, count.value, problem.value, order, port_result)
            for mode, fn in clients.items():
                tag.value, value.value = 98, 97
                ok = fn(*arguments, c.byref(tag), c.byref(value))
                if not ok or (tag.value, value.value) != expected:
                    raise ValueError(f'{mode} {arguments}: {ok, tag.value, value.value}, expected {expected}')
            counts[fault] += 1
    return dict(sorted(counts.items()))


def value_library(out, lake, cc):
    rows = [' '.join(row[k] for k in ('parents', 'availability', 'root', 'depth', 'fuel', 'tag', 'value'))
            for row in histories()]
    observed = {}
    for mode in ('inline', 'shared'):
        source = out / (mode + '.vive')
        run([ROOT / 'surface/vive', 'emit-core-export', HERE / 'source.vive', '--entry', 'run',
             '--core-library', CORE / 'std/owned_vector.vive', '--core-query', 'compiled',
             '--lake', lake, '--calls', mode, '--output', source])
        run([CORE / '.lake/build/bin/vive', 'check', source])
        sdk = out / mode
        run([CORE / '.lake/build/bin/nativeC', 'export-many', source, sdk,
             'surface_export', 'vive_entry', '--value-root', 'vive_entry'])
        run([cc, '-O2', '-shared', '-fPIC', '-I', CORE / 'runtime', '-include', sdk / 'vive_entry.h',
             sdk / 'vive_entry.c', '-o', sdk / 'libvive.so'])
        caller = out / f'caller-{mode}'
        run([cc, '-std=c11', '-I', sdk, HERE / 'library.c', '-L', sdk, '-lvive',
             f'-Wl,-rpath,{sdk}', '-o', caller])
        subprocess.run([caller], input='\n'.join(rows) + '\n', text=True, check=True)
        observed[mode] = len(rows)
    return dict(value_header_histories_per_mode=observed)


def replay(out, lake, cc):
    port = out / 'port'
    port.mkdir()
    stock = build(ROOT / 'ports/defradb/dag_history/order.vive', 'causal_order',
                  'vive_causal_order', port, cc)
    clients, selected = {}, {}
    for mode in ('inline', 'shared'):
        directory = out / mode
        directory.mkdir()
        program = directory / 'source.vive'
        run([ROOT / 'surface/vive', 'emit-core-export', HERE / 'source.vive', '--entry', 'run',
             '--core-library', CORE / 'std/owned_vector.vive', '--core-query', 'compiled',
             '--lake', lake, '--calls', mode, '--output', program])
        run([CORE / '.lake/build/bin/vive', 'check', program])
        selected[mode] = reference(program, lake)
        clients[mode] = build(program, 'surface_export', 'vive_causal_client', directory, cc)
    counts = compare(stock, clients)
    report = dict(source_revision=run(['git', 'rev-parse', 'HEAD']).strip(),
                  reference_per_mode=selected, native_inputs_per_worker=sum(counts.values()),
                  native_workers=['original Core port', *clients], outcomes=counts)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default=os.environ.get('LAKE', 'lake'))
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    parser.add_argument('--out', type=Path)
    parser.add_argument('--value-library', action='store_true',
                        help='run the frozen histories through the generated Core by-value C header and shared library')
    args = parser.parse_args()
    exercise = value_library if args.value_library else replay

    def execute(out):
        report = exercise(out, args.lake, args.cc)
        (out / 'summary.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps(report))

    if args.out:
        out = args.out.resolve()
        out.mkdir()
        execute(out)
    else:
        with tempfile.TemporaryDirectory() as directory:
            execute(Path(directory))


if __name__ == '__main__':
    main()
