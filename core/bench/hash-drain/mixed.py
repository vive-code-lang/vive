"""Follow original residents through rehash, a partial drain, closure and refill."""
import argparse
from itertools import product
import os
from pathlib import Path
import runpy
import subprocess as sp
import sys
import tempfile

from histories import BIN, CORE, HERE, digest, trace
from hash_backing import BACKING
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls, native_rows, owner_trace

resize_model = runpy.run_path(str(HERE.parent / "hash-resize/check.py"))["model"]


def expected(family, owned, case, denied):
    cap, n, holes, take, refill = case
    resize = (cap, n, holes, 0 if holes == 0 else 2, 40 if holes == 0 else 0)
    (ok, _, attempts), releases, changed, capacity = resize_model(family, resize, owned, denied)
    if not ok:
        return (0, 0, attempts), releases, None
    for tag in range(refill):
        if owned:
            attempts += 1
            if attempts - 1 == denied:
                return (0, 0, attempts), releases, changed
            releases.append((attempts - 1, 16, tag))
        if tag == capacity:
            for _ in range(BACKING[family].allocations):
                attempts += 1
                if attempts - 1 == denied:
                    return (0, 0, attempts), releases, changed
            capacity = BACKING[family].grow(capacity)
    return (1, 33 * digest(n, holes, take, refill) + 2 + int(changed), attempts), releases, changed


def check(tmp, sanitize):
    stock = tmp / "stock"
    sp.run([os.environ["RUSTC"], "--edition=2021", "-O", HERE / "stock.rs", "-o", stock], check=True)
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    cases = list(product((0, 20), (0, 5, 9), (0, 1, 2), (0, 2, 16), (0, 3)))
    for index, family in enumerate(("map", "set")):
        native = ref = original = refused = 0
        answers = native_rows(stock, [(index, *c, 1) for c in cases])
        assert list(map(int, answers)) == [expected(family, False, c, -1)[0][1] for c in cases]
        for owned in (False, True):
            src = trace(tmp, family, owned, resize=True)
            (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", src, "drain_trace", "vive_hash_drain"]))
            exe = tmp / "native"
            sp.run([os.environ["CC"], "-std=c11", "-O2", *flags, "-I", CORE / "runtime", "-I", tmp,
                    HERE / "audit.c", "-o", exe], check=True)
            trials = [(c, -1) for c in cases]
            for case in cases:
                cap, n, holes, take, refill = case
                if (cap, n, take, refill) in ((20, 9, 2, 3), (0, 0, 0, 3)):
                    count = expected(family, owned, case, -1)[0][2]
                    trials.extend((case, i) for i in range(count + 1))
            outputs = native_rows(exe, [(*case, deny) for case, deny in trials])
            samples = []
            for i, ((case, deny), line) in enumerate(zip(trials, outputs, strict=True)):
                hdr, members, changed = expected(family, owned, case, deny)
                ok, h, attempts, actual = owner_trace(line)
                assert (ok, h, attempts) == hdr, (family, owned, case, deny, hdr, line)
                assert sorted(actual) == sorted(members), (family, owned, case, deny, actual, members)
                native += 1
                refused += changed is False
                original += len(actual)
                if i % 37 == 0 or changed is False:
                    samples.append(Call("drain_trace", case, h if ok else None, deny=deny, fuel=1_000_000))
            ref += len(check_calls(src, samples, CORE))
        assert refused and original
        print(f"{family}: {len(cases)} Rust, {native} native, {ref} Reference, {original} original releases, "
              f"{refused} refused replacements followed by drain", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), parser.parse_args().sanitize)
