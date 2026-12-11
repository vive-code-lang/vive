"""Distinguish original resident key allocations from equal-content query allocations."""
import argparse
import gzip
import itertools
import json
from pathlib import Path

from check import CORE, HERE, UNLIMITED, Call, check_history, compile_products, pack, run


def native(binaries, rows):
    release, sanitized = (run([binary], rows) for binary in binaries)
    assert release == sanitized
    result = []
    for row in release.splitlines():
        ok, mask, attempts, *trace = row.split()
        events = []
        for event in trace:
            index, size, tag = map(int, event.split(","))
            assert size == 16
            events.append((index, tag))
        assert len({index for index, _ in events}) == len(events)
        result.append((int(ok), int(mask), int(attempts), events))
    assert len(result) == len(rows)
    return result


def conserve(shape, events, originals, ok):
    n, _, width, code = shape
    keys = [100 + ((code >> (4*i)) & 15) for i in range(width)]
    if not ok:
        # A partly constructed map or query vector may dispose in bucket order.
        assert all((i, tag) in originals or tag in keys for i, tag in events)
        return
    queries = events[:width]
    assert [tag for _, tag in queries] == keys[::-1]
    assert [i for i, _ in queries] == sorted((i for i, _ in queries), reverse=True)
    assert events[width:] == originals and len(originals) == 2*n


def key_call(n, order, width, code, denied, ok, result):
    return Call("owned_key_image", (n, order, width, code), result if ok else None,
                fuel=3_000_000, deny=-1 if denied == UNLIMITED else denied)


def qualify(out, issuer):
    out.mkdir()
    binaries, rust = compile_products(out, issuer, key_owners=True)
    patterns = [(), (0,), (15,), (0, 1), (1, 0), (1, 1, 7), (7, 7, 1), (7, 1, 7), (0, 3, 2, 1),
                (9, 1, 9, 3, 0), (0, 1, 2, 3, 4, 5, 6, 7), (15,)*8]
    cases = [(n, order, len(keys), pack(keys)) for n, order, keys in
             itertools.product((0, 1, 4, 9, 16), range(2), patterns)]
    shapes = sorted({c[:2] for c in cases})
    baseline = dict(zip(shapes, native(binaries, [(*s, 0, 0, -1) for s in shapes]), strict=True))
    stock = [list(map(int, row.split())) for row in run([out / "stock", "--owned-keys"], [(*c, 0) for c in cases]).splitlines()]
    normal = native(binaries, [(*c, -1) for c in cases])
    reference = []
    counts = dict(histories=0, original_key_allocations=0, original_value_allocations=0, query_allocations=0,
                  denied_histories=0, setup_denials=0, open_denials=0)
    with gzip.open(out / "histories.tsv.gz", "wt") as tape:
        for j, (case, image, (ok, mask, attempts, events)) in enumerate(zip(cases, stock, normal, strict=True)):
            n, order, width, _ = case
            expected = 256 * image[0] + sum(1 << i for i,v in enumerate(image[3:3+width]) if v)
            assert ok and mask == expected, (case, expected, mask)
            base = baseline[n,order][3]
            assert sorted(v for _,v in base) == [*(100+i for i in range(n)), *(700+i for i in range(n))]
            conserve(case, events, base, ok)
            counts["histories"] += 1
            counts["original_key_allocations"] += n
            counts["original_value_allocations"] += n
            counts["query_allocations"] += width
            print(*case, -1, ok, mask, *events, file=tape)
            if j % 3 == 0:
                reference.append((*case, UNLIMITED, ok, mask))
            if n not in (1,4,9) or width not in (0,3,5): continue
            for denied, (ok, observed, _, events) in enumerate(native(binaries, [(*case,i) for i in range(attempts)])):
                conserve(case, events, base, ok)
                counts["denied_histories"] += 1
                counts["setup_denials"] += not ok
                if ok:
                    assert observed in (0, mask)
                    counts["open_denials"] += bool(mask and not observed)
                print(*case, denied, ok, observed, *events, file=tape)
                if n == 4 and order == 0 and width == 5:
                    reference.append((*case, denied, ok, observed))
    count = check_history(issuer, HERE / "owned_keys.vive", out, ((r, key_call(*r)) for r in reference))
    counts["reference"] = f"{count} owned-key histories"
    counts.update(source=run(["git", "-C", CORE, "rev-parse", "HEAD"]).strip(),
                  issuer=run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(), rust=rust)
    (out / "qualification.json").write_text(json.dumps(counts, indent=2) + "\n")
    print(json.dumps(counts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--issuer", type=Path, default=CORE)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    qualify(args.out, args.issuer)
