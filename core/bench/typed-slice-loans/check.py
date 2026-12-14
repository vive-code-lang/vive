"""Compare owned or lexically split vector edits with safe Rust disjoint children."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SOURCE = HERE / "witness.vive"
MAX = (1 << 64) - 1
TAGS = (11, 22, 33, 44, 101, 202)


def expected(mid, li, ri, selector, deny, *, owns_suffix=True):
    if 0 <= deny <= 6:
        settled = list(reversed(TAGS[:max(deny-1, 0)]))
        return 0, 0, deny+1, settled
    cells, first, second = list(TAGS[:4]), TAGS[4], TAGS[5]
    allocates = owns_suffix and mid < 4
    status = 1 if mid > 4 or (allocates and deny == 7) else 0
    if not status:
        for side in ((1, 0) if selector >= 8 else (0, 1)):
            if side == 0:
                if li >= mid:
                    status = 2
                    break
                cells[li], first = first, cells[li]
            else:
                if ri >= 4 - mid:
                    status = 3
                    break
                cells[mid+ri], second = second, cells[mid+ri]
    observation = [*cells, first, second, status][selector & 7]
    return 1, observation, 7 + int(allocates), [first, second, *reversed(cells)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--client", choices=("owned", "direct", "forward"), default="owned")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    source = SOURCE
    owns_suffix = args.client == "owned"
    if not owns_suffix:
        helper, entry = (("halves.vive", "edit_lexical_halves") if args.client == "direct"
                         else ("forward_pair.vive", "edit_forwarded_halves"))
        source = out / "witness.vive"
        owned = os.path.relpath(HERE / "owned_halves.vive", out)
        selected = os.path.relpath(HERE / "lexical" / helper, out)
        base = SOURCE.read_text().replace('"owned_halves.vive"', f'"{owned}"')
        source.write_text(f'import "{selected}" ({entry} as edit_halves)\n' +
                          base.replace("edit_owned_halves as edit_halves, ", ""))
    cc = os.environ.get("CC", "cc")
    rust = os.environ.get("RUSTC", "rustc")
    run = lambda argv, **kw: sp.run(argv, check=True, capture_output=True, **kw)
    run([BIN / "vive", "check", source])
    rejection = sp.run([BIN / "vive", "check", HERE / "shared_rejection.vive"], capture_output=True, text=True)
    assert rejection.returncode == 1 and "live read span or reference" in rejection.stderr, rejection.stderr
    unit = run([BIN / "nativeC", "export", source, "witness", "vive_shift"]).stdout
    (out / "unit.c").write_bytes(unit)
    run([cc, "-O2", "-std=c11", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
         "-I", CORE / "runtime", "-I", out, HERE.parent / "vector-shifts/audit.c", "-o", out / "native"])
    run([rust, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
         HERE / "stock_export.rs", "-o", out / "stock.a"])
    run([cc, "-O2", HERE / "stock.c", HERE.parent / "owned-vector/alloc_audit.c", out / "stock.a",
         "-pthread", "-ldl", "-lm", "-o", out / "stock"])
    controls = [(mid, li, ri, ordinal + 8*reverse) for mid, li, ri, reverse, ordinal in
                product((0, 1, 2, 3, 4, 5, MAX), (0, 1, 3, 4, MAX), (0, 1, 3, 4, MAX), range(2), range(7))]
    encode = lambda rows: "".join(" ".join(map(str, row))+"\n" for row in rows)
    stock = run([out / "stock"], input=encode(controls), text=True)
    allocations = set()
    for case, result, audit in zip(controls, stock.stdout.splitlines(), stock.stderr.splitlines(), strict=True):
        assert int(result) == expected(*case, -1, owns_suffix=owns_suffix)[1]
        counts = tuple(map(int, audit.split()))
        assert sum(counts[:3]) == counts[3] and counts[4] == 0
        allocations.add(counts)
    trials = [(*case, -1) for case in controls]
    trials.extend((2, 1, 0, selector, deny) for selector, deny in product((*range(7), *range(8, 15)), range(8)))
    tape = encode(trials)
    (out / "cases").write_text(tape)
    native = run([out / "native"], input=tape, text=True).stdout
    (out / "native.rows").write_text(native)
    observed = native.splitlines()
    for case, line in zip(trials, observed, strict=True):
        ok, value, attempts, tags = expected(*case, owns_suffix=owns_suffix)
        events = [f"{TAGS.index(tag)+1},16,{tag}" for tag in tags]
        assert line.split() == [str(ok), str(value), str(attempts), *events], (case, line, tags)
    # Both edit orders, split refusal, a failure after one edit, and the suffix allocation refusal.
    references = [(mid, li, ri, ordinal + 8*reverse, deny)
        for mid, li, ri, reverse, deny in ((2, 1, 0, 0, -1), (2, 1, 0, 1, -1),
        (5, 0, 0, 0, -1), (2, 1, 4, 0, -1), (2, 4, 0, 1, -1), (2, 1, 0, 0, 7))
        for ordinal in range(7)]
    if not owns_suffix:
        references.extend((2, 1, 0, 6, deny) for deny in range(7))
    for *words, deny in references:
        opts = ["--deny-allocation", str(deny)] if deny >= 0 else []
        value = json.loads(run([BIN / "nativeC", "reference", source, "witness", *map(str,words), *opts]).stdout)
        ok, word, _, _ = expected(*words, deny, owns_suffix=owns_suffix)
        assert value == {"status": "ok" if ok else "err", "result": word if ok else None}, (words, deny, value)
    for i, wanted in enumerate((11, 44, 33, 22)):
        value = json.loads(run([BIN / "nativeC", "reference", source, "mixed_witness", str(i)]).stdout)
        assert value == {"status":"ok","result":wanted}
    summary = dict(client=args.client, stock=len(controls), native=len(trials), reference=len(references),
                   mixed_root_reference=4, stock_allocations=sorted(allocations),
                   shared_rejection=rejection.stderr.strip())
    (out / "qualification.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
