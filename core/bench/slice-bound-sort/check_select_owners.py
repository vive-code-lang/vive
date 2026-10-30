"""Check owning rank selection and refusal against Rust, including partially permuted inputs."""
import argparse
import json
import os
from pathlib import Path

from check_words import CORE, HERE, run


def cases():
    for n in (0, 1, 2, 7, 16, 17, 33, 65, 129):
        for cut in sorted({0, n//2, n, n+1}):
            for half in (0, 1):
                start, stop = (0, cut) if half == 0 else (cut, n)
                length = stop-start if cut <= n else 0
                for rank in sorted({0, length//2, max(0, length-1), length}):
                    for shape in range(4):
                        for reverse in (0, 1):
                            for blocked in sorted({0, start+1, start+length//2+1, n+1}):
                                yield n, cut, half, shape, reverse, blocked, rank


def image(seed, tags):
    for tag in reversed(tags):
        seed = (seed*33+tag) % (1 << 64)
    return seed


def verify(values, success, case):
    n, cut, half, shape, reverse, blocked, rank = case
    original = list(range(1, n+1))
    assert sorted(values) == original
    start, stop = (0, cut) if half == 0 else (cut, n)
    valid = cut <= n and rank < stop-start
    if not valid:
        assert not success and values == original
        return
    assert values[:start] == original[:start] and values[stop:] == original[stop:]
    if not success:
        assert blocked in original[start:stop]
        return
    def key(tag):
        value = (tag-1, n-tag+1, ((tag-1)*11939+17) % 23, 1)[shape]
        return -value if reverse else value
    selected = [key(tag) for tag in values[start:stop]]
    expected = sorted(key(tag) for tag in original[start:stop])[rank]
    assert selected[rank] == expected
    assert all(x <= expected for x in selected[:rank])
    assert all(x >= expected for x in selected[rank+1:])


def qualify(issuer, out):
    out.mkdir()
    src = HERE/"owners.vive"
    bind = issuer/".lake/build/bin"
    stock = out/"stock"
    rust = os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    run([rust, "--edition=2021", "-O", HERE/"owner_stock.rs", "-o", stock])
    (out/"unit.c").write_text(run([bind/"nativeC", "export", src, "select_residents", "vive_owned_select",
                                   "--trust-foreign-module", src]))
    rows = list(cases())
    tape = "".join(" ".join(map(str, row))+"\n" for row in rows)
    (out/"cases.tsv").write_text(tape)
    gold = run([stock], tape)
    (out/"stock.tsv").write_text(gold)
    native = []
    for flavor, flags in [("release", ["-O3", "-march=x86-64-v3"]),
                          ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])]:
        exe = out/flavor
        run([os.environ["CC"], *flags, "-DSELECT_NTH", "-std=c11", "-I", out, "-I", issuer/"runtime",
             HERE/"owner_host.c", "-o", exe])
        result = run([exe], tape)
        (out/(flavor+".tsv")).write_text(result)
        native.append(result)
    assert native[0] == native[1]
    stats = dict(histories=len(rows), selected=0, refused_comparator=0, refused_bounds=0,
                 changed_on_refusal=0, differing_rust_status=0, original_owner_observations=0,
                 allocations_during_selection=0)
    refs = []
    for case, line, stock_line in zip(rows, native[0].splitlines(), gold.splitlines(), strict=True):
        n, cut, half, shape, reverse, block, rank = case
        digest, attempts, *events = line.split()
        assert int(attempts) == 0
        decoded = [tuple(map(int, event.split(":"))) for event in reversed(events)]
        assert len(decoded) == len({i for i, _ in decoded}) == n
        ids = [tag for _, tag in decoded]
        digest = int(digest)
        success = digest == image(8, ids)
        assert success or digest == image(7, ids)
        stock_status, *stock_ids = map(int, stock_line.split())
        verify(ids, success, case)
        verify(stock_ids, bool(stock_status), case)
        stats["differing_rust_status"] += success != bool(stock_status)
        start, stop = (0, cut) if half == 0 else (cut, n)
        if success:
            stats["selected"] += 1
        elif cut > n or rank >= stop-start:
            stats["refused_bounds"] += 1
        else:
            stats["refused_comparator"] += 1
            stats["changed_on_refusal"] += ids != list(range(1, n+1))
        stats["original_owner_observations"] += n
        if (n in (2, 17, 33) and cut in (n, n+1) and half == 0 and shape in (0, 2)
                and reverse == 0 and block in (0, n//2+1) and rank in (0, n//2, n)):
            refs.append(("select_residents", *case, 1, digest))
    assert stats["changed_on_refusal"] > 0
    plain = out/"reference.vive"
    program = src.read_text()
    for line in program.splitlines():
        if line.startswith("import "):
            program = program.replace(line, "import "+os.path.relpath(HERE/line[7:], out))
        elif line.startswith("private foreign trusted nounwind proc phase "):
            program = program.replace(line, "private proc phase in point:word ok = err =\n  return ok\nend")
    plain.write_text(program)
    reference = out/"reference.tsv"
    reference.write_text("".join(" ".join(map(str, row))+"\n" for row in refs))
    stats["reference"] = run(["lean", "--run", HERE/"Reference.lean", plain, reference]).strip()
    stats.update(source=run(["git", "-C", CORE, "rev-parse", "HEAD"]).strip(), rust=version)
    (out/"qualification.json").write_text(json.dumps(stats, indent=2)+"\n")
    print(json.dumps(stats), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issuer", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    args = p.parse_args()
    qualify(args.issuer, args.out)
