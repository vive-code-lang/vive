"""Exercise nested owner, buffer and sparse descriptors through indexed exchanges."""
import argparse
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

from check import CORE, HERE, MASK, NATIVE
from core.tests.integration.reference_cases import Call, check_calls, native_rows, owner_trace


def expected(kind, index, other):
    items, held = [1, 2, 3], None if kind == 2 else 4
    accepted = index < 3 and (kind in (0, 2) or other < 3)
    if accepted:
        if kind == 0:
            items[index], held = held, items[index]
        elif kind == 1:
            items[index], items[other] = items[other], items[index]
        else:
            held = items.pop(index)
    attempts = 1  # Outer buffer, then each record's owners and backing stores.
    owners = {}
    for id_ in range(1, 4 if kind == 2 else 5):
        head = (attempts, 16, id_)
        attempts += 2  # Head allocation and dense backing.
        dense = []
        for pos in range(id_):
            dense.append((attempts, 16, id_ * 100 + pos))
            attempts += 1
        attempts += 1  # Sparse backing.
        sparse = []
        for pos in range(1 + id_ % 2):
            sparse.append((attempts, 16, id_ * 1000 + pos))
            attempts += 1
        owners[id_] = head, dense, sparse
    h, events = int(accepted), []

    def word(value):
        nonlocal h
        h = (h * 257 + value) & MASK

    def owner(event):
        word(event[2])
        word(event[2] ^ 90)
        events.append(event)

    for id_ in [*([held] if held is not None else []), *reversed(items)]:
        head, dense, sparse = owners[id_]
        word(id_)
        owner(head)
        word(id_)
        word(id_ + 1)
        for event in reversed(dense):
            owner(event)
        word(len(sparse))
        word(id_ + 2)
        for event in sparse:
            owner(event)
    return h, attempts, events


def main(sanitize):
    indices = (0, 1, 2, 3, MASK)
    exchanges = [(0, i, 0) for i in indices] + [(1, i, j) for i, j in product(indices, repeat=2)]
    removals = [(2, i, 0) for i in indices]
    source = HERE / "aggregate.vive"
    flags = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] if sanitize else []
    refs = []
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        for entry, cases in (("aggregate", exchanges), ("nested_remove", removals)):
            (tmp / "unit.c").write_bytes(subprocess.check_output([NATIVE, "export", source, entry, "vive_aggregate"]))
            exe = tmp / entry
            subprocess.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", CORE / "runtime",
                            "-I", tmp, HERE / "aggregate.c", "-o", exe], check=True)
            rows = native_rows(exe, ((*args, -1) for args in cases))
            for args, row in zip(cases, rows, strict=True):
                digest, attempts, events = expected(*args)
                assert owner_trace(row) == (1, digest, attempts, events), (args, row, digest, attempts, events)
                refs.append(Call(entry, args, digest, attempts=attempts))

            # Setup is independent of the edit position. Refuse each partially
            # built record and check the identities of every allocated payload.
            args = cases[0]
            _, attempts, payloads = expected(*args)
            rows = native_rows(exe, ((*args, deny) for deny in range(attempts)))
            for deny, row in zip(range(attempts), rows, strict=True):
                ok, result, calls, events = owner_trace(row)
                assert (ok, result, calls) == (0, 0, deny + 1)
                assert sorted(events) == sorted(p for p in payloads if p[0] < deny)
                refs.append(Call(entry, args, None, deny=deny, attempts=calls))
        check_calls(source, refs, CORE)
    refused = len(refs) - len(exchanges) - len(removals)
    print(f"{len(exchanges)} nested exchanges, {len(removals)} removals and "
          f"{refused} refused setups passed disposal and Reference checks")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    main(parser.parse_args().sanitize)
