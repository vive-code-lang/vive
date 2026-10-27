"""Compare suffix disposal, retained capacity and original payloads with Rust Vec."""
import argparse
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SOURCE = HERE / "suffix.vive"
MASK = (1 << 64) - 1


def expected(n, boundary, mode, deny):
    if deny == 0:
        return False, 0, 1, []
    items = list(range(n))
    if 1 <= deny <= n:
        return False, 0, deny + 1, items[:deny - 1][::-1]
    keep = 0 if mode == 1 else min(boundary, n)
    drops = items[keep:]
    items = items[:keep]
    if mode == 2:
        drops.extend(items)
        items = []
    h = (7 * 33 + len(items)) * 33 + n + 3
    for i in (n, n + 1):
        if i + 1 == deny:
            return False, 0, deny + 1, drops + items[::-1]
        items.append(i)
    for i in reversed(items):
        h = (h * 33 + i) & MASK
        drops.append(i)
    return True, h, n + 3, drops


def refusals(tmp):
    module = os.path.relpath(CORE / "std/owned_vector.vive", tmp)
    cases = {
        "truncate-pending": ("resource Pending data:owner", "Vector<Pending>",
                             "call vector_truncate<Pending> vec at -> done done", "no implicit disposer"),
        "clear-pending": ("resource Pending data:owner", "Vector<Pending>",
                          "call vector_clear<Pending> vec -> done done", "no implicit disposer"),
        "truncate-borrowed": ("", "Vector<word>", "locals view:ref<word>\n"
                             "  buffer.borrow view vec 0 else done\n"
                             "  call vector_truncate<word> vec at -> release release\n"
                             "release:\n  drop view", "live read span or reference"),
    }
    for name, (decl, ty, body, reason) in cases.items():
        source = tmp / (name + ".vive")
        source.write_text(f"import {module}\n{decl}\nproc bad in vec:{ty} at:word ok = err =\n"
                          f"  {body}\ndone:\n  return ok\nend\n")
        check = sp.run([BIN / "vive", "check", source], text=True, capture_output=True)
        assert check.returncode == 1 and reason in check.stderr, (name, check.stderr)
    return len(cases)


def run(tmp, sanitize):
    cases = [(n, boundary, mode) for n in (0, 1, 2, 5, 9, 17)
             for boundary in sorted({0, 1, n // 2, n, n + 1, MASK}) for mode in range(4)]
    rust = tmp / "rust"
    sp.run([os.getenv("RUSTC", "rustc"), "--edition=2021", "-O", HERE / "stock.rs", "-o", rust], check=True)
    stock_input = "".join(f"{n} {b} {m}\n" for n, b, m in cases)
    rows = sp.check_output([rust], input=stock_input, text=True).splitlines()
    for case, row in zip(cases, rows, strict=True):
        _, h, _, drops = expected(*case, -1)
        assert list(map(int, row.split())) == [h, *drops], (case, row)

    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", SOURCE, "suffix", "vive_probe"]))
    native = tmp / "native"
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC", "cc"), "-std=c11", "-O2", *flags, "-I", CORE / "runtime", "-I", tmp,
            HERE.parent / "positioned-compaction/audit.c", "-o", native], check=True)
    trials = [(n, b, m, deny) for n, b, m in cases for deny in [-1, *range(n + 4)]]
    raw = "".join(" ".join(map(str, args)) + "\n" for args in trials)
    outputs = sp.check_output([native], input=raw, text=True).splitlines()
    refs = 0
    for i, (case, row) in enumerate(zip(trials, outputs, strict=True)):
        n, b, m, deny = case
        ok, h, count, drops = expected(*case)
        fields = row.split()
        assert list(map(int, fields[:3])) == [int(ok), h, count], (case, row)
        assert [tuple(map(int, event.split(","))) for event in fields[3:]] == [
            (item + 1, 16, item) for item in drops], (case, row, drops)
        if deny == -1 or i % 19 == 0:
            policy = [] if deny == -1 else ["--deny-allocation", str(deny)]
            result = json.loads(sp.check_output([BIN / "nativeC", "reference", SOURCE, "suffix",
                                                 str(n), str(b), str(m), *policy]))
            assert result == dict(status="ok" if ok else "err", result=h if ok else None), (case, result)
            refs += 1
    rejected = refusals(tmp)
    print(f"{len(cases)} stock Vec histories, {len(trials)} original allocation/drop histories, "
          f"{refs} Reference, {rejected} checker refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), parser.parse_args().sanitize)
