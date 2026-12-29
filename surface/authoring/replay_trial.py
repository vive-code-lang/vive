# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Check two ordered deliveries against a Python model using an installed Vive and a C11 compiler.

Run without a mode for both orders of every case. Add --failure FILE to save
one unexpected observation, or --record FILE --case short-interrupt --order
right-first to save a selected run even when it passes. Repeat with --replay FILE.
The canonical JSON checksum detects edits, not authorship. Only the checkout's
fixed provider is trusted. No paths, commands or source come from the record.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().with_name('replay')
RUNTIME = HERE.parents[2] / 'core/runtime'
SOURCE = HERE / 'sender.vive'
SINK = HERE / 'sink.c'
INPUTS = dict(left=0x1234, right=0xabcd, fill=0xee, sentinel=123456789)
ORDERS = ('left-first', 'right-first')
UNSUPPORTED = ['OS thread scheduling and races', 'signals and kernel I/O', 'process death and crash durability']
# One decision per reached boundary, never a bag of fault switches.
CODES = dict(go='g', cancel='c', allocate='a', deny='d', write='w', short='s',
             refuse='r', interrupt='i', finish='f', fail='x')
CASES = {
    'complete': 'go allocate go write go write go finish',
    'allocation-refusal': 'go deny',
    'short-resume': 'go allocate go short go write go short go write go finish',
    'provider-refusal': 'go allocate go refuse finish',
    'short-refusal': 'go allocate go short go refuse finish',
    'cleanup-failure': 'go allocate go write go write go fail',
    'refusal-cleanup': 'go allocate go write go refuse fail',
    'cancel-before-allocation': 'cancel',
    'cancel-before-write': 'go allocate cancel finish',
    'cancel-after-short': 'go allocate go short cancel finish',
    'cancel-between': 'go allocate go write cancel finish',
    'cancel-before-cleanup': 'go allocate go write go write cancel finish',
    'interrupt': 'go allocate go interrupt finish',
    'short-interrupt': 'go allocate go write go short go interrupt finish',
}


def model(inputs, decisions):
    """Consume the tape by byte offset, independently of the two native calls."""
    steps = iter(decisions)
    words = [inputs['left'], inputs['right']]
    if next(steps) == 'right-first':
        words.reverse()
    data = [inputs['fill']] * 4
    events = []

    def proceed(stage):
        go = next(steps) == 'go'
        events.append(['checkpoint', stage, int(go)])
        return go

    def transfer():
        offset = 0
        while offset < 4:
            if not proceed(offset + 1):
                return 1
            value = words[offset // 2] >> (8 * (offset % 2))
            width = 2 - offset % 2
            choice = next(steps)
            error = {'refuse': 2, 'interrupt': 3}.get(choice, 0)
            count = 0 if error else 1 if choice == 'short' else width
            events.append(['write', value, width, count, error])
            if error:
                return error
            data[offset:offset + count] = value.to_bytes(2, 'little')[:count]
            offset += count
        return 0 if proceed(5) else 1

    ok, out = False, inputs['sentinel']
    if proceed(0):
        allocated = next(steps) == 'allocate'
        events.append(['allocate', 16, int(allocated)])
        if allocated:
            status = transfer()
            ok = next(steps) == 'finish'
            events.extend([['finish', status, int(ok)], ['release']])
            if ok:
                out = status
    if next(steps, None) is not None:
        raise ValueError('unused model decisions')
    return dict(events=events, ok=int(ok), out=out, bytes=data, live=0)


def identity(vive, cc):
    def version(tool):
        return subprocess.check_output([tool, '--version'], text=True).splitlines()[0]

    sources = (Path(__file__), SOURCE, SINK, RUNTIME / 'vive_buffers.h')
    files = {p.name: sha256(p.read_bytes()).hexdigest() for p in sources}
    return dict(files=files, vive=version(vive), cc=version(cc), system=platform.system(), machine=platform.machine())


def case(identity, name, order):
    decisions = [order, *CASES[name].split()]
    return dict(format='vive-delivery-v1', identity=identity, case=name, inputs=INPUTS, decisions=decisions,
                expected=model(INPUTS, decisions), unsupported=UNSUPPORTED)


def encode(record):
    body = json.dumps(record, sort_keys=True, allow_nan=False).encode()
    packet = dict(record, sha256=sha256(body).hexdigest())
    return (json.dumps(packet, indent=2, sort_keys=True) + '\n').encode()


def decode(blob, local):
    # Rebuild all executable inputs and the oracle from a finite catalog. Exact
    # bytes also reject duplicate keys, bool-for-int substitutions and extras.
    try:
        saved = json.loads(blob)
        name, order = saved['case'], saved['decisions'][0]
        if name not in CASES or order not in ORDERS or not isinstance(saved['actual'], dict):
            raise ValueError
        current = case(local, name, order)
        if encode(dict(current, actual=saved['actual'])) != blob:
            raise ValueError
    except (ValueError, IndexError, KeyError, TypeError, RecursionError) as error:
        raise ValueError('invalid replay, edited decisions or different fixture/toolchain identity') from error
    return current, saved['actual']


def check_record(record):
    """Exercise replay intake on observations including refusals, not just clean exits."""
    local = record['identity']
    encoded = encode(record)
    restored, previous = decode(encoded, local)
    if dict(restored, actual=previous) != record:
        raise ValueError('record did not round trip')
    # Even a fresh checksum cannot authorize a new input or a different tape.
    for edited in (dict(record, inputs=dict(INPUTS, left=0)),
                   dict(record, decisions=record['decisions'] + ['write']),
                   dict(record, command='other')):
        try:
            decode(encode(edited), local)
        except ValueError:
            continue
        raise ValueError('accepted an edited record')


def build(vive, cc, work):
    with (work / 'sender.c').open('wb') as unit:
        subprocess.run([vive, 'export', SOURCE, 'deliver', 'vive_deliver', '--trust-foreign-module', SOURCE],
                       stdout=unit, check=True)
    exe = work / 'deliver'
    subprocess.run([cc, '-std=c11', '-O2', '-I', work, '-I', RUNTIME, SINK, '-o', exe], check=True)
    return exe


def observe(exe, plan):
    args = plan['inputs']
    order, *actions = plan['decisions']
    tape = ''.join(CODES[action] for action in actions)
    fields = (args['left'], args['right'], ORDERS.index(order), args['sentinel'], args['fill'], tape)
    try:
        run = subprocess.run([exe], input=' '.join(map(str, fields)) + '\n', text=True,
                             capture_output=True, timeout=5)
    except subprocess.TimeoutExpired:
        return dict(harness='timeout')  # Never interpret a watchdog as cancellation.
    if run.returncode or run.stderr:
        return dict(exit=run.returncode, stdout=run.stdout[:1024], stderr=run.stderr[:1024])
    try:
        *events, result = map(json.loads, run.stdout.splitlines())
        return dict(result, events=events)
    except (ValueError, TypeError):
        return dict(harness='malformed observer result', stdout=run.stdout[:1024])


def run(args):
    cc = os.environ.get('CC', 'cc')
    local = identity(args.vive, cc)
    previous = None
    if args.replay:
        with args.replay.open('rb') as stream:
            blob = stream.read(32769)
        if len(blob) > 32768:
            raise ValueError('replay exceeds 32 KiB')
        plan, previous = decode(blob, local)
        plans = [plan]
    elif args.record:
        plans = [case(local, args.case, args.order)]
    else:
        plans = [case(local, name, order) for name in CASES for order in ORDERS]

    with TemporaryDirectory() as directory:
        exe = build(args.vive, cc, Path(directory))
        for plan in plans:
            actual = observe(exe, plan)
            record = dict(plan, actual=actual)
            passed = actual == plan['expected']
            reproduced = previous == actual if previous is not None else None
            if args.record:
                args.record.write_bytes(encode(record))
            if not passed or reproduced is False:
                if args.failure:
                    args.failure.write_bytes(encode(record))
                print(json.dumps(dict(record, previous=previous, matched=passed, reproduced=reproduced), indent=2))
                return 1
            if previous is not None:
                print(json.dumps(dict(record, matched=True, reproduced=True), indent=2))
                return 0
            if not args.record:
                check_record(record)
    print(json.dumps(dict(checked=len(plans), matched=True, replayed=previous is not None,
                          identity=local, unsupported=UNSUPPORTED)))
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', default='vive')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--record', type=Path, help='write one canonical JSON run')
    mode.add_argument('--replay', type=Path, help='compare one run to both its model and saved observation')
    mode.add_argument('--failure', type=Path, help='save the first mismatch in the full matrix')
    parser.add_argument('--case', choices=CASES)
    parser.add_argument('--order', choices=ORDERS)
    args = parser.parse_args()
    if args.record:
        args.case = args.case or 'short-interrupt'
        args.order = args.order or 'left-first'
    elif args.case or args.order:
        parser.error('--case and --order select a run for --record only')
    try:
        raise SystemExit(run(args))
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
