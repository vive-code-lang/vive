"""Check both allocations of each moved record on every build-refusal schedule."""
import argparse
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

from check import CORE, HERE, NATIVE
from core.tests.integration.reference_cases import Call, check_calls, native_rows, owner_trace
from measure import digest


def oracle(kind, n, mode, denied):
    calls = 0
    events = []
    ids = []

    def allocate():
        nonlocal calls
        attempt = calls
        calls += 1
        return attempt != denied

    def release(id_, second):
        events.append((1 + 2 * id_ + second, 16, id_ + (71 if second else 0)))

    def refuse():
        for id_ in reversed(ids):
            release(id_, True)
            release(id_, False)
        return 0, 0, calls, events

    if n and not allocate():
        return refuse()
    for id_ in range(n):
        if not allocate():
            return refuse()
        if not allocate():
            release(id_, False)
            return refuse()
        ids.append(id_)
    for i in range(min(64, n)):
        src = (i * 2654435761 + 109) & (n - 1) if mode else 0
        if kind == 'ordered_edits':
            dest = (i * 2246822507 + 24690) & (n - 1) if mode else n - 1
            ids.insert(dest, ids.pop(src))
        else:
            ids[src], ids[-1] = ids[-1], ids[src]
    for id_ in reversed(ids):
        release(id_, False)
        release(id_, True)
    return 1, digest(kind, n, mode), calls, events


def main(sanitize):
    cases = [(n, mode, denied) for n, mode in product(range(10), (0, 1))
             for denied in range(-1, 2*n + 2)]
    flags = ['-fsanitize=address,undefined', '-fno-omit-frame-pointer'] if sanitize else []
    reference = 0
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for kind in ('ordered_edits', 'swap_edits'):
            source = HERE / f'{kind}.vive'
            (tmp / 'unit.c').write_bytes(subprocess.check_output(
                [NATIVE, 'export', source, f'{kind}_run', 'vive_edit']))
            exe = tmp / kind
            subprocess.run([os.getenv('CC', 'cc'), '-O2', *flags, '-I', CORE/'runtime',
                            '-I', tmp, HERE/'wide_audit.c', '-o', exe], check=True)
            refs = []
            rows = native_rows(exe, cases)
            for args, row in zip(cases, rows, strict=True):
                want = oracle(kind, *args)
                assert owner_trace(row) == want, (kind, args, row, want)
                n, mode, deny = args
                refs.append(Call(f"{kind}_run", (n, mode), want[1] if want[0] else None, deny=deny))
            check_calls(source, refs, CORE)
            reference += len(refs)
    print(f'{2*len(cases)} dual-owner allocation histories and {reference} reference cases passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    main(parser.parse_args().sanitize)
