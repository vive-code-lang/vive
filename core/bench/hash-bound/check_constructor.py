"""Deny each constructor backing and retry using the returned, original builder."""
import argparse
import itertools
import json
import os
from pathlib import Path

from check import CORE, HERE, run


def qualify(issuer, out):
    out.mkdir()
    rust, cc = os.environ["RUSTC"], os.environ["CC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    stock = out/"stock"
    run([rust, "--edition=2021", "-O", HERE/"stock.rs", "-o", stock])
    src = HERE/"constructor.vive"
    tools = issuer/".lake/build/bin"
    (out/"checked.stdout").write_text(run([tools/"vive", "check", src]))
    cases = list(itertools.product((17, 23, 2**64-1), (0, 1, 7, 33, 129)))
    reference, stats = [], {}
    for mode, name in enumerate(("map_constructor", "set_constructor")):
        work = out/name
        work.mkdir()
        unit = work/"owner_unit.c"
        unit.write_text(run([tools/"nativeC", "export", src, name, "vive_owners", "--trust-foreign-module", src]))
        binaries = []
        for flavor, flags in [("release", ["-O3"]), ("fatal", ["-O2", "-fsanitize=address,undefined",
                                                             "-fno-sanitize-recover=all"])]:
            exe = work/flavor
            run([cc, *flags, "-std=c11", "-I", work, "-I", issuer/"runtime", HERE/"owner_host.c", "-o", exe])
            binaries.append(exe)
        def observe(cases):
            tape = "".join(" ".join(map(str, row))+"\n" for row in cases)
            first, second = (run([exe], tape) for exe in binaries)
            assert first == second
            return [tuple(map(int, line.split())) for line in first.splitlines()]
        gold = list(map(int, run([stock, "constructor"], "".join(f"{mode} {seed} {cap}\n" for seed, cap in cases)).splitlines()))
        expected = dict(zip(cases, gold, strict=True))
        normals = observe([(*case, -1) for case in cases])
        denials, records = [], []
        for case, (opened, start, attempts, digest) in zip(cases, normals, strict=True):
            assert (opened, start, digest) == (1, 1, expected[case])
            assert bool(attempts) == bool(case[1])
            denials.extend((*case, i) for i in range(attempts))
            records.append((*case, -1, attempts, digest))
            reference.append((name, *case, 1000000, digest))
        for (seed, cap, denied), (opened, start, attempts, digest) in zip(denials, observe(denials), strict=True):
            assert (opened, start, attempts, digest) == (0, 1, denied+1, expected[seed, cap])
            records.append((seed, cap, denied, attempts, digest))
            reference.append((name, seed, cap, start+denied, digest))
        (work/"attempts.tsv").write_text("".join(" ".join(map(str, row))+"\n" for row in records))
        stats[name] = dict(normal=len(normals), forced_refusals_and_retries=len(denials),
                           distinct_backing_attempts=max(row[2] for row in normals))
    plain = out/"reference.vive"
    program = src.read_text().replace("import policies.vive", "import "+os.path.relpath(HERE/"policies.vive", out))
    plain.write_text(program.replace("private foreign trusted nounwind proc observe c bound_marker in phase:word opened:word ok = err =",
                                     "private proc observe in phase:word opened:word ok = err =\n  return ok\nend"))
    tape = out/"reference.tsv"
    tape.write_text("".join(" ".join(map(str, row))+"\n" for row in reference))
    observed = run(["lean", "--run", HERE/"Reference.lean", plain, tape, "deny"]).strip()
    facts = dict(source=run(["git", "-C", CORE, "rev-parse", "HEAD"]).strip(), rust=version,
                 collections=stats, reference=observed)
    (out/"qualification.json").write_text(json.dumps(facts, indent=2)+"\n")
    print(json.dumps(facts), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issuer", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    qualify(args.issuer, args.out)
