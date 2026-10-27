"""Check positioned cursor custody against an independent owned-element model."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BINS = CORE / ".lake/build/bin"
MASK = 2**64 - 1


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
        inputs = "".join(" ".join(map(str, row)) + "\n" for row in rows)
        references = 0
        for entry in ("probe", "drop_probe"):
            (tmp / "unit.c").write_bytes(subprocess.check_output([BINS / "nativeC", "export", source, entry, "vive_probe"]))
            subprocess.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", CORE / "runtime", "-I", tmp,
                            HERE / "audit.c", "-o", executable], check=True)
            outputs = subprocess.check_output([executable], input=inputs, text=True).splitlines()
            assert len(outputs) == len(rows)
            for index, (arguments, output) in enumerate(zip(rows, outputs, strict=True)):
                ok, digest, calls, events = expected(*arguments)
                if entry == "drop_probe":
                    digest = (1 if arguments[1] <= arguments[0] else 3) if ok else 0
                fields = output.split()
                assert list(map(int, fields[:3])) == [ok, digest, calls], (entry, arguments, output, (ok, digest, calls))
                assert [tuple(map(int, field.split(","))) for field in fields[3:]] == events, (entry, arguments, output, events)
                if arguments[3] == -1 or index % 37 == 0:
                    denied = ["--deny-allocation", str(arguments[3])] if arguments[3] >= 0 else []
                    ref = json.loads(subprocess.check_output([BINS / "nativeC", "reference", source, entry, *map(str, arguments[:3]), *denied]))
                    assert ref == {"status": "ok" if ok else "err", "result": digest if ok else None}, (entry, arguments, ref)
                    references += 1
        rejection(tmp, "borrow", "import storage\nproc bad in vec:buffer<word> at:word ok = err =\n"
                  "  locals view:ref<word> cur:compact<word>\n  buffer.borrow view vec 0 else fail\n"
                  "  compact.open cur vec at else fail\n  fault\nfail:\n  fault\nend\n", "live read span or reference")
        rejection(tmp, "outcome", "import storage\nproc bad in vec:buffer<word> at:word ok = err =\n"
                  "  locals cur:compact<word>\n  compact.open cur vec at\n  fault\nend\n", "requires")
        rejection(tmp, "pending", "import storage\nresource Pending data:owner\nproc bad in vec:buffer<Pending> at:word ok - err -\n"
                  "  locals cur:compact<Pending>\n  compact.open cur vec at else fail\n  drop cur\n  drop at\n"
                  "  return ok\nfail:\n  fault\nend\n", "no implicit disposer")
    print(f"{2*len(rows)} positioned owner/backing histories, {references} Reference cases and 3 rejections passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    main(parser.parse_args().sanitize)
