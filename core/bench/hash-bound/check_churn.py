"""Compare reserved removal, free-slot reuse and full-digest collisions against Rust."""
import argparse
import itertools
import json
import os
from pathlib import Path

from check import CORE, HERE, run


def qualify(issuer, out):
    out.mkdir()
    cc, rust = os.environ["CC"], os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    stock = out / "stock"
    run([rust, "--edition=2021", "-O", HERE / "churn_stock.rs", "-o", stock])
    src = HERE / "churn.vive"
    tools = issuer / ".lake/build/bin"
    (out / "checked.stdout").write_text(run([tools / "vive", "check", src]))
    cases = list(itertools.product((0, 1, 2, 6, 7, 15, 16, 33, 129, 512), (0, 1, 3, 7), (17, 23)))
    tape = "".join(" ".join(map(str, row)) + "\n" for row in cases)
    (out / "cases.tsv").write_text(tape)
    refs, stats = [], {}
    for mode, name in ((0, "rotate_churn"), (1, "constant_churn"), (2, "band_churn"), (2, "band_growth")):
        growing = name == "band_growth"
        build = out / name
        build.mkdir()
        unit = build / "churn_unit.c"
        unit.write_text(run([tools / "nativeC", "export", src, name, "vive_churn",
                             "--trust-foreign-module", src]))
        gold = run([stock, str(mode)], tape)
        (build / "rust.tsv").write_text(gold)
        stock_rows = [tuple(map(int, line.split())) for line in gold.splitlines()]
        for flavor, opts in [("release", ["-O3", "-march=x86-64-v3"]),
                             ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])]:
            exe = build / flavor
            run([cc, "-std=c11", *opts, "-I", issuer / "runtime", "-I", build,
                 HERE / "churn_host.c", "-o", exe])
            result = run([exe], tape)
            (build / (flavor + ".tsv")).write_text(result)
            attempts = []
            for row, line, (digest, _) in zip(cases, result.splitlines(), stock_rows, strict=True):
                observed, allocations = map(int, line.split())
                assert observed == digest and bool(allocations) == bool(growing and row[1]), (name, row, line)
                attempts.append(allocations)
            for denied in range(max(attempts)):
                refused = run([exe, str(denied)], tape)
                (build / f"{flavor}-deny-{denied}.tsv").write_text(refused)
                for line, (digest, _), normal in zip(refused.splitlines(), stock_rows, attempts, strict=True):
                    assert tuple(map(int, line.split())) == (digest, min(normal, denied+1))
        for row, (digest, _) in zip(cases, stock_rows, strict=True):
            if row[0] in (0, 2, 7, 16) and row[1] in (1, 3) and row[2] == 17:
                refs.append((name, *row, digest))
        stats[name] = dict(histories=len(cases), stock_wave_allocations=sum(a for _, a in stock_rows),
                           vive_wave_allocations=sum(attempts), forced_reserve_refusals=sum(attempts))
    # The allocation bracket is a native observer. The checked algorithm runs unchanged in Reference.
    reference_src = out / "churn.vive"
    source = src.read_text().replace("import policies.vive", "import "+os.path.relpath(HERE/"policies.vive", out))
    mark = "private foreign trusted nounwind proc mark c policy_churn_marker in phase:word ok = err ="
    reference_src.write_text(source.replace(mark, "private proc mark in phase:word ok = err =\n  return ok\nend"))
    reference = out / "reference.tsv"
    reference.write_text("".join(" ".join(map(str, row))+"\n" for row in refs))
    observed = run(["lean", "--run", HERE/"Reference.lean", reference_src, reference]).strip()
    facts = dict(source=run(["git", "-C", CORE, "rev-parse", "HEAD"]).strip(), rust=version,
                 policies=stats, reference=observed)
    (out/"qualification.json").write_text(json.dumps(facts, indent=2)+"\n")
    print(json.dumps(facts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--issuer", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    qualify(args.issuer, args.out)
