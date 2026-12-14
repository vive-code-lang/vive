"""Check positioned cursor custody against an independent owned-element model."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BINS = CORE / ".lake/build/bin"
MASK = 2**64 - 1
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import check_owner_calls


def expected(n, start, operation, deny):
    if deny == 0:
        return 0, 0, 1, []
    h, events = 0, []
    calls = 1
    cells = []
    def settle(item):
        nonlocal h
        events.append((item + 1, 16, item))
        h = ((h * 33 + item) * 33 + (item ^ 90)) & MASK
    for item in range(n):
        calls += 1
        if deny == calls - 1:
            for resident in reversed(cells):
                settle(resident)
            return 0, 0, calls, events
        cells.append(item)
    h = 3 if start > n else 1
    if start <= n and operation:
        before, unread = cells[:start], cells[start:]
        def take(back):
            nonlocal h
            if unread:
                settle(unread.pop(-1 if back else 0))
            else:
                h = (h * 33 + 255) & MASK
        take(operation == 2)
        if operation == 3:
            take(True)
        cells = before + unread
    h = ((h * 33 + n + 3) * 33 + len(cells)) & MASK
    for item in reversed(cells):
        settle(item)
    return 1, h, calls, events


def rejection(tmp, name, body, reason):
    path = tmp / (name + ".vive")
    path.write_text(body)
    outcome = subprocess.run([BINS / "vive", "check", path], capture_output=True, text=True)
    assert outcome.returncode == 1 and reason in outcome.stderr, (name, outcome)


def main(sanitize):
    rows = [(n, start, op, deny) for n in (0, 1, 2, 5, 9, 17)
            for start in sorted({0, 1, n // 2, n, n + 1, MASK}) for op in range(4)
            for deny in [-1, *range(n + 2)]]
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        source = HERE / "probe.vive"
        flags = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] if sanitize else []
        executable = tmp / "probe"
        references = 0
        for entry in ("probe", "drop_probe"):
            (tmp / "unit.c").write_bytes(subprocess.check_output([BINS / "nativeC", "export", source, entry, "vive_probe"]))
            subprocess.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", CORE / "runtime", "-I", tmp,
                            HERE / "audit.c", "-o", executable], check=True)

            def oracle(args, deny):
                ok, digest, calls, events = expected(*args, deny)
                if entry == "drop_probe":
                    digest = (1 if args[1] <= args[0] else 3) if ok else 0
                return ok, digest, calls, events

            references += check_owner_calls(CORE, source, entry, executable, rows, oracle)
        rejection(tmp, "borrow", "fn bad take vec:buffer<word>, at:word -> out:word ! vec\n"
                  "  using borrowed := &vec[0]\n  compact.open(cur, vec, at)?\n  out = borrowed\n  drop cur\n",
                  "live read span or reference")
        rejection(tmp, "outcome", "fn bad take vec:buffer<word>, at:word ! vec\n"
                  "  compact.open(cur, vec, at)\n  drop cur\n",
                  "requires")
        rejection(tmp, "pending", "resource Pending data:owner\n"
                  "fn bad take vec:buffer<Pending>, at:word ! vec\n  compact.open(cur, vec, at)?\n  drop cur\n",
                  "no implicit disposer")
    print(f"{2*len(rows)} positioned owner/backing histories, {references} Reference cases and 3 rejections passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    main(parser.parse_args().sanitize)
