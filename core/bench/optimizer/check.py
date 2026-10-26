"""Compare native optimized programs with the raw machine and independent results."""

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(HERE.parent))
from native import check as native


def cases():
    directory = HERE / "differential"
    alternate = ("--branch-false",)
    chase = directory / "chase.vive"
    links = [2, 5, 1]
    for args, cursor in [((), 0), (alternate, 1)]:
        digest, steps = (1 << 64) - 1, 0
        while cursor < len(links):
            cursor = links[cursor]
            digest = (2 * digest + cursor) % (1 << 64)
            steps += 1
        yield native.Case(chase, args, "ok", {1: cursor, 2: digest, 3: steps}, {0: 1})
    yield native.Case(chase, ("--allocation-fails",), "err", {}, {})

    replace = directory / "replace.vive"
    yield native.Case(replace, (), "ok", {1: 19, 2: 0, 3: 1}, {0: 2})
    yield native.Case(replace, alternate, "ok", {1: 19, 2: 23, 3: 2}, {0: 2})
    yield native.Case(replace, ("--deny", "0", "1"), "err", {1: 2, 2: 23, 3: 3}, {0: 1})
    yield native.Case(replace, ("--allocation-fails",), "err", {1: 2, 2: 71, 3: 3}, {})

    relay = directory / "relay.vive"
    for flags, sent in [((), 4), (alternate, 8)]:
        channel = {"sent": [sent], "received": [sent], "discarded": []}
        yield native.Case(relay, flags, "ok", {0: sent, 1: 3 * sent ^ sent}, {}, libraries={"channel": channel})
    yield native.Case(relay, ("--channel-io-error",), "err", {0: 4, 1: 17}, {},
                      libraries={"channel": {"sent": [], "received": [], "discarded": []}})

    digest = 0
    for item in range(1024):
        digest = (33 * digest + item) % (1 << 64)
    yield native.Case(HERE / "scalars/call-loop.vive", (), "ok", {2: digest}, {})

    moved = HERE / "copy/moved.vive"
    for flags, count in [((), 3), (alternate, 4)]:
        source = [1, 2, 3, 4] + [0] * 4
        dest = [0] * 8
        source[1:1 + count] = source[:count]
        dest[:count] = source[:count]
        dest[4:] = dest[:4]
        yield native.Case(moved, flags, "ok", {4: dest[7]}, {0: 1, 1: 1}, (2, 1, 0, 3, 4))
    yield native.Case(moved, ("--allocation-fails",), "err", {}, {})
    yield native.Case(moved, ("--deny", "1", "0"), "err", {}, {0: 1})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, help="test an existing nativeC binary instead of building it")
    parser.add_argument("--sanitize", action="store_true", help="enable address and undefined-behavior sanitizers")
    args = parser.parse_args()
    if args.backend:
        backend = args.backend.resolve()
        if (backend.parent / "runtime").is_dir():
            native.RUNTIME = backend.parent / "runtime"
    else:
        native.run(["lake", "build", "nativeC"])
        backend = CORE / ".lake/build/bin/nativeC"
    compiler = os.environ.get("CC", "gcc" if args.sanitize else "clang")
    flags = ["-O3"]
    if args.sanitize:
        flags.extend(["-fsanitize=address,undefined", "-fno-sanitize-recover=all"])
    checks = list(cases())
    with tempfile.TemporaryDirectory(prefix="vive-optimizer-check-") as tmp:
        for source in sorted({c.source for c in checks}):
            exe = Path(tmp) / source.stem
            native.compile_native(backend, compiler, source, exe, *flags)
            for case in (c for c in checks if c.source == source):
                observed = json.loads(native.run([exe, *case.args], timeout=10))
                reference = json.loads(native.run([backend, "reference", source, *case.args], timeout=10))
                native.verify(case, observed, reference)
    print(f"{len(checks)} native runs matched the raw machine, expected words, receipts and channel history.")


if __name__ == "__main__":
    main()
