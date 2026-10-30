"""Compare field reads from nested owned octet slices with Rust's checked slice APIs."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

from check import MAX, run

HERE = Path(__file__).resolve().parent
ISSUER = "c1e9d78e5dbe2045c330d0e988d769dea863d85b"


def cases():
    rows = set()
    pattern = bytes.fromhex("0123456789abcdeffedcba9854673210")
    for size in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 33, 256):
        data = bytes(range(256)) if size == 256 else (pattern * 3)[:size]
        ranges = {(0, 0, size), (size, 0, 0), (size, 1, 0), (size+1, 0, 0),
                  (0, 0, size+1), (MAX, 0, 0), (0, MAX, 0), (0, 0, MAX)}
        for start, skip in product(range(min(7, size)+1), (0, 1, 2)):
            available = size-start-skip
            if available >= 0:
                for count in {0, min(7, available), min(8, available),
                              min(9, available), max(0, available-1), available}:
                    ranges.add((start, skip, count))
        for start, skip, count in ranges:
            offsets = {0, 1, 2, 3, 7, 8, MAX}
            if count <= size:
                offsets.update(max(0, count-width) for width in (1, 2, 3, 4, 6, 8))
                offsets.update((count, count+1))
            for index, layout in product(offsets, range(12)):
                rows.add((start, skip, count, index, layout, data))
    return sorted(rows)


def grade(issuer, out):
    out.mkdir()
    bins = issuer / ".lake/build/bin"
    source = HERE / "field.vive"
    run(["git", "-C", issuer, "diff", "--quiet", ISSUER, "--", "Vive", "runtime"])
    checked = run([bins/"vive", "check", source]).strip()
    version = run([os.environ["RUSTC"], "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    run([os.environ["RUSTC"], "--edition=2021", "-O", HERE/"fields.rs", "-o", out/"stock"])
    rows = cases()
    tape = "".join(f"{a} {b} {c} {d} {e} {raw.hex() or '-'}\n" for a,b,c,d,e,raw in rows)
    (out/"cases.txt").write_text(tape)
    gold = run([out/"stock"], tape).splitlines()
    assert len(gold) == len(rows)
    (out/"rust.tsv").write_text("\n".join(gold)+"\n")
    unit = out/"field.c"
    unit.write_text(run([bins/"nativeC", "export", source, "field", "vive_octet_field"]))
    for label, flags in [("release", ["-O3"]),
                         ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])]:
        exe = out/label
        run([os.environ["CC"], *flags, "-std=c11", "-I", issuer/"runtime", unit, HERE/"field.c", "-o", exe])
        actual = run([exe], tape).splitlines()
        (out/(label+".tsv")).write_text("\n".join(actual)+"\n")
        assert len(actual) == len(gold)
        for i, (got, want) in enumerate(zip(actual, gold, strict=True)):
            assert got == want, (label, i, rows[i], got, want)
    selected = {i for i in range(0, len(rows), max(1, len(rows)//320))}
    for layout in range(11):
        for good in (False, True):
            selected.add(next(i for i,(row,want) in enumerate(zip(rows,gold,strict=True))
                              if row[4] == layout and want.startswith(str(int(good))+" ")))
    reference_tape = out/"reference.tsv"
    with reference_tape.open("w") as f:
        for i in sorted(selected):
            *args, raw = rows[i]
            print(*args, *gold[i].split(), *raw, file=f)
    reference = run(["lean", "--run", HERE/"FieldReference.lean", source, reference_tape]).strip().splitlines()
    assert f"{len(selected)} complete octet field frames" in reference, reference
    wrong = HERE/"word-slice-field.vive"
    refusals = {}
    for name, cmd in [("check", [bins/"vive", "check", wrong]),
                      ("reference", [bins/"nativeC", "reference", wrong, "wrong"]),
                      ("export", [bins/"nativeC", "export", wrong, "wrong", "vive_wrong"])]:
        res = subprocess.run(cmd, text=True, capture_output=True)
        diagnostic = (res.stderr or res.stdout).strip()
        assert res.returncode == 1 and "slice<u8>" in diagnostic, (name, diagnostic)
        refusals[name] = diagnostic
    by_layout = {j: sum(row[4] == j and want.startswith("1 ") for row,want in zip(rows,gold,strict=True))
                 for j in range(11)}
    assert all(by_layout.values())
    q = dict(source=run(["git", "-C", HERE, "rev-parse", "HEAD"]).strip(), compiler=ISSUER,
             checked=checked, rust=version, rows=len(rows), successes=sum(by_layout.values()),
             refused=len(rows)-sum(by_layout.values()), by_layout=by_layout, reference=reference,
             nonoctet_refusals=refusals)
    (out/"qualification.json").write_text(json.dumps(q, indent=2)+"\n")
    print(json.dumps(q))


if __name__ == "__main__":
    grade(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
