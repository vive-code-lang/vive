"""Compare stock Rust's simultaneous mutable lookups with linear Vive value ownership."""
import argparse
import gzip
import itertools
import json
import os
from pathlib import Path
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
UNLIMITED = 1_000_000
sys.path.insert(0, str(CORE.parent))
from core.bench.host_oracle import check_history, word_view
from core.tests.integration.reference_cases import Call


def run(argv, rows=()):
    tape = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    proc = subprocess.run(argv, input=tape, text=True, capture_output=True)
    if proc.returncode:
        raise RuntimeError((list(map(str, argv)), proc.stdout[-400:], proc.stderr[-2200:]))
    return proc.stdout


def pack(keys):
    return sum(key << (4 * i) for i, key in enumerate(keys))


def corpus():
    rng = random.Random(39151)
    patterns = {(), (0,), (15,), (0, 0), (15, 15), (1, 0), (0, 1),
                (4, 4, 1), (1, 1, 4), (4, 1, 4), (15, 0, 1, 15),
                (0, 1, 2, 3, 4, 5, 6, 7), (15,) * 8}
    for width in (2, 3, 4, 5, 6, 8):
        for _ in range(12):
            patterns.add(tuple(rng.randrange(10) for _ in range(width)))
    return [(n, order, len(keys), pack(keys), mode)
            for n, order, keys, mode in itertools.product((0, 1, 4, 9, 16), range(2), sorted(patterns), range(6))]


def compile_products(out, issuer, key_owners=False):
    emit = issuer / ".lake/build/bin/nativeC"
    source, entry, host = (("owned_keys.vive", "owned_key_image", "owned_host.c") if key_owners
                           else ("receiver.vive", "disjoint_image", "host.c"))
    (out / "unit.c").write_text(run([emit, "export", HERE / source, entry, "vive_" + entry]))
    binaries = []
    for name, flags in (("release", ["-O3"]), ("sanitized", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])):
        exe = out / name
        run([os.environ["CC"], *flags, "-std=c11", "-I", out, "-I", issuer / "runtime", HERE / host, "-o", exe])
        binaries.append(exe)
    rust = os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    run([rust, "--edition=2021", "-Copt-level=3", HERE / "stock.rs", "-o", out / "stock"])
    return binaries, version


def native(binaries, rows):
    fast, sanitized = (run([exe], rows) for exe in binaries)
    assert fast == sanitized
    result = []
    for line in fast.splitlines():
        body, owners = line.split(" |")
        attempts, ok, *image = map(int, body.split())
        events = [tuple(map(int, cell.split(":"))) for cell in owners.split()]
        result.append((attempts, ok, image, events))
    assert len(result) == len(rows)
    return result


def conserve(case, image, events, base, denied):
    n, _, width, code, mode = case
    query = [(code >> (4 * i)) & 15 for i in range(width)]
    hits = [rank for rank in query if rank < n]
    ids = [attempt for attempt, _ in base]
    assert base == list(zip(ids, range(700, 700 + n)))
    if not image[0]:
        assert events == base
        return 0
    assert len(set(hits)) == len(hits) and image[2] == len(hits)
    original = ids.copy()
    if mode == 2 and width >= 2 and max(query[:2]) < n:
        a, b = query[:2]
        ids[a], ids[b] = ids[b], ids[a]
    replaced = []
    if mode == 3:
        # A fresh equal payload has a different allocator ID from every original.
        for rank in hits:
            final_id = events[len(events)-n+rank][0]
            if final_id == original[rank]:
                assert denied >= 0
            else:
                assert final_id not in original and final_id != denied
                ids[rank] = final_id
                replaced.append((original[rank], 700 + rank))
    assert events == replaced + list(zip(ids, image[3+width:])), (case, denied, image, events, base)
    assert len({i for i, _ in events}) == len(events)
    return len(replaced)


def checked_rejections(issuer):
    errors = {"discard": "no implicit disposer", "reopen": "not definitely live", "borrow": "live read span or reference"}
    result = {}
    for name, error in errors.items():
        p = subprocess.run([issuer / ".lake/build/bin/vive", "check", HERE / "rejected" / (name + ".vive")],
                           capture_output=True, text=True)
        assert p.returncode and error in p.stderr + p.stdout, (name, p.stdout, p.stderr)
        result[name] = error
    return result


def map_call(n, order, width, code, mode, denied, ok, *words):
    dst, image = word_view(words, 4 + width + n)
    return Call("disjoint_image", (n, order, width, code, mode, dst), len(words) if ok else None,
                after=image, fuel=3_000_000, deny=-1 if denied == UNLIMITED else denied)


def qualify(out, issuer):
    out.mkdir()
    binaries, version = compile_products(out, issuer)
    cases = corpus()
    shapes = sorted({c[:2] for c in cases})
    baseline = dict(zip(shapes, native(binaries, [(*shape, 0, 0, 0, -1) for shape in shapes]), strict=True))
    counts = dict(histories=0, repeated_hit_refusals=0, repeated_missing_opens=0, hits=0,
                  held_swaps=0, missing_returns=0, displaced_returns=0, replacements=0,
                  setup_denials=0, open_denials=0, replacement_denials=0, denied_histories=0)
    reference = []
    with gzip.open(out / "histories.tsv.gz", "wt") as tape:
        for begin in range(0, len(cases), 100):
            part = cases[begin:begin+100]
            stock = [list(map(int, line.split())) for line in run([out / "stock"], part).splitlines()]
            actual = native(binaries, [(*case, -1) for case in part])
            for j, (case, expected, (_, ok, image, owners)) in enumerate(zip(part, stock, actual, strict=True), begin):
                n, _, width, code, mode = case
                assert ok and image == expected, (case, expected, image)
                keys = [(code >> (4*i)) & 15 for i in range(width)]
                missing = [k for k in keys if k >= n]
                base = baseline[case[:2]][3]
                counts["replacements"] += conserve(case, image, owners, base, -1)
                counts["histories"] += 1
                counts["hits"] += image[2]
                counts["repeated_hit_refusals"] += not image[0]
                counts["repeated_missing_opens"] += bool(image[0] and len(missing) != len(set(missing)))
                counts["held_swaps"] += bool(mode == 2 and image[0] and width >= 2 and max(keys[:2]) < n)
                counts["missing_returns"] += bool(mode == 4 and image[1])
                counts["displaced_returns"] += bool(mode == 5 and image[1])
                print(*case, -1, ok, *image, file=tape)
                if j % 89 == 0 or (n == 4 and case[1] == 0 and keys in ([0, 1], [4, 4, 1], [1, 1, 4])):
                    reference.append((*case, UNLIMITED, ok, *image))
        for n, order, keys, mode in itertools.product((0, 1, 4, 9), range(2),
                ((), (0, 1), (3, 1, 0, 15), (1, 1, 15), (15, 15, 0)), (0, 2, 3, 4, 5)):
            case = (n, order, len(keys), pack(keys), mode)
            (attempts, _, accepted, success), = native(binaries, [(*case, -1)])
            base = baseline[case[:2]][3]
            refused = [0] * (3 + len(keys)) + [v for _, v in base]
            for denied, (_, ok, image, owners) in enumerate(native(binaries, [(*case, i) for i in range(attempts)])):
                counts["denied_histories"] += 1
                if not ok:
                    assert not image and all(event in base for event in owners)
                    counts["setup_denials"] += 1
                elif not image[0]:
                    assert image == refused and owners == base
                    counts["open_denials"] += bool(accepted[0])
                else:
                    assert image == accepted
                    hits = image[2]
                    done = conserve(case, image, owners, base, denied)
                    if mode == 3:
                        denied_new = any(i == denied and i not in {oid for oid, _ in base} for i, _ in success)
                        assert done == hits - int(denied_new)
                        counts["replacement_denials"] += denied_new
                print(*case, denied, ok, *image, file=tape)
                if n <= 4 and not order and mode in (0, 3, 5) and keys == (3, 1, 0, 15):
                    reference.append((*case, denied, ok, *image))
    count = check_history(issuer, HERE / "receiver.vive", out, ((r, map_call(*r)) for r in reference))
    counts["reference"] = f"{count} complete disjoint map frames"
    counts["rejections"] = checked_rejections(issuer)
    counts.update(source=run(["git", "-C", CORE, "rev-parse", "HEAD"]).strip(),
                  issuer=run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(), rust=version)
    (out / "qualification.json").write_text(json.dumps(counts, indent=2) + "\n")
    print(json.dumps(counts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--issuer", type=Path, default=CORE)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    qualify(args.out, args.issuer)
