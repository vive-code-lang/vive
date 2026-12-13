"""Compare field reads from nested owned octet slices with Rust's checked slice APIs."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

from check import MAX, run

HERE = Path(__file__).resolve().parent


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


def search_cases():
    rows = set()
    for size in (0, 1, 7, 8, 9, 16, 33, 255, 256, 257, 511, 512, 513, 769):
        masks = [bytes([37])*size, bytes((i % 256 for i in range(size)))]
        rare = bytearray([19])*size
        for pos in (0, 7, 127, 255, 256, 258, 511, 512, size-1):
            if 0 <= pos < size:
                rare[pos] = 165
        masks.append(bytes(rare))
        for raw in masks:
            ranges = {(0,0,size),(0,0,size+1),(size,0,0),(MAX,0,0),(0,MAX,0),(0,0,MAX)}
            for start in {0, min(3,size), size//2, max(0,size-1)}:
                for skip in (0, 1, 5):
                    left = size-start-skip
                    if left >= 0:
                        ranges.update((start,skip,count) for count in
                                      {0,left,max(0,left-1),min(8,left),min(256,left),min(257,left)})
            for first,skip,count in ranges:
                for target,reverse in product((0, 1, 19, 37, 127, 165, 255, 256, MAX), (0,1)):
                    rows.add((first,skip,count,target,reverse,raw))
    # Single and repeated hits on both sides of every growing reverse block.
    # Matching bytes just outside the selected view must remain invisible.
    for distance in (7, 8, 9, 255, 256, 257, 767, 768, 769, 1791, 1792, 1793,
                     3839, 3840, 3841, 7935, 7936, 7937):
        size = 8192
        last = size - 3
        pos = last - distance
        for duplicate in (False, True):
            raw = bytearray([164]) * size
            raw[0] = raw[pos] = raw[last + 1] = 165
            if duplicate:
                raw[pos - 1] = 165
            for first, skip, count in [(0, 1, last), (2, 3, last - 4),
                                       (pos, 1, last - pos), (pos, 0, 1)]:
                for target, reverse in product((165, 163), (0, 1)):
                    rows.add((first, skip, count, target, reverse, bytes(raw)))
    return sorted(rows)


def grade(issuer, out, seek=False):
    out.mkdir()
    bins = issuer / ".lake/build/bin"
    entry = "seek" if seek else "field"
    source = HERE / (entry+".vive")
    compiled = run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip()
    checked = run([bins/"vive", "check", source]).strip()
    version = run([os.environ["RUSTC"], "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    run([os.environ["RUSTC"], "--edition=2021", "-O", HERE/("seek.rs" if seek else "fields.rs"), "-o", out/"stock"])
    rows = search_cases() if seek else cases()
    tape = "".join(f"{a} {b} {c} {d} {e} {raw.hex() or '-'}\n" for a,b,c,d,e,raw in rows)
    (out/"cases.txt").write_text(tape)
    gold = run([out/"stock"], tape).splitlines()
    assert len(gold) == len(rows)
    (out/"rust.tsv").write_text("\n".join(gold)+"\n")
    unit = out/"field.c"
    unit.write_text(run([bins/"nativeC", "export", source, entry, "vive_octet_field"]))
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
    representatives = {}
    for index, (row, want) in enumerate(zip(rows, gold, strict=True)):
        representatives.setdefault((row[4], want.startswith("1 ")), index)
    selected.update(representatives.values())
    reference_tape = out/"reference.tsv"
    with reference_tape.open("w") as f:
        for i in sorted(selected):
            *args, raw = rows[i]
            print(*args, *gold[i].split(), *raw, file=f)
    reference = subprocess.check_output(
        ["lake", "-d", issuer, "env", "lean", "--run", HERE/"FieldReference.lean", source, reference_tape, entry],
        env={"VIVE_LIBRARY_ROOT": str(issuer.parent), **os.environ}, text=True).splitlines()
    assert f"{len(selected)} complete octet {entry} frames" in reference, reference
    bad = [("word-needle.vive", "expected u8"), ("non-octet-search.vive", "expected slice<u8>")] if seek else [
        ("word-slice-field.vive", "expected slice<u8>")]
    refusals = {}
    for name, message in bad:
        wrong = HERE/name
        results = {}
        for route, cmd in [("check", [bins/"vive", "check", wrong]),
                           ("reference", [bins/"nativeC", "reference", wrong, "wrong"]),
                           ("export", [bins/"nativeC", "export", wrong, "wrong", "vive_wrong"])]:
            res = subprocess.run(cmd, text=True, capture_output=True)
            diagnostic = (res.stderr or res.stdout).strip()
            assert res.returncode == 1 and message in diagnostic, (route, diagnostic)
            results[route] = diagnostic
        refusals[name] = results
    groups = range(2) if seek else range(11)
    hits = {j: sum(row[4] == j and want.startswith("1 ") for row,want in zip(rows,gold,strict=True))
            for j in groups}
    assert all(hits.values())
    q = dict(source=run(["git", "-C", HERE, "rev-parse", "HEAD"]).strip(), compiler=compiled,
             checked=checked, rust=version, rows=len(rows), successes=sum(hits.values()),
             refused=len(rows)-sum(hits.values()), successes_by_mode=hits, entry=entry, reference=reference,
             nonoctet_refusals=refusals)
    (out/"qualification.json").write_text(json.dumps(q, indent=2)+"\n")
    print(json.dumps(q))


if __name__ == "__main__":
    grade(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), "--seek" in sys.argv[3:])
