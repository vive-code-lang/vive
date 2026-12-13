"""Compare a deque operation in isolation and in the complete owning lifecycle."""
import csv
from importlib import import_module
import json
import os
import subprocess

from .host_oracle import outline_worker, worker_symbol

read = import_module(".owned-vector.scoped_ir", __package__).read


def run(*args):
    return subprocess.check_output(args, text=True, env={**os.environ, "LD_BIND_NOW": "1"})


def profile(issuer, out, client, *, entry, export, worker, region):
    cc, cxx = "/usr/bin/clang-18", "/usr/bin/clang++-18"
    rustc = os.environ.get("RUSTC", "rustc")
    flags = ["-O3", "-march=x86-64-v3"]
    native = issuer / ".lake/build/bin/nativeC"
    out.mkdir()
    (out / "main.c").write_text(client.DRIVER)
    run(cc, *flags, "-c", out / "main.c", "-o", out / "main.o")
    controls, profiles, refs, comparisons = [], [], [], []
    for kind in ("word", "owner"):
        dest = out / kind
        dest.mkdir()
        source = client.make(dest, kind)
        unit = run(native, "export", source, entry, export)
        (dest / "unit.c").write_text(unit)
        symbol = worker_symbol(issuer, source, entry, worker)
        (dest / "outlined.c").write_text(outline_worker(unit, symbol, region))
        owned = kind == "owner"
        for role, compiler, src, options in (
            ("vive", cc, dest / "outlined.c", ["-std=c11", "-I", issuer / "runtime"]),
            ("clang", cxx, client.HERE / "cost.cpp", ["-std=c++20", "-stdlib=libstdc++"]),
        ):
            obj = dest / (role + ".o")
            run(compiler, *flags, *options, *(["-DOWNED"] if owned else []), "-c", src, "-o", obj)
            run(compiler, obj, out / "main.o", "-ldl", "-lm", "-pthread", "-o", dest / role)
        archive = dest / "stock.a"
        run(rustc, "--edition=2021", "--crate-type", "staticlib", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3",
            *(["--cfg", "owned"] if owned else []), client.HERE / "cost.rs", "-o", archive)
        run(cc, out / "main.o", archive, "-ldl", "-lpthread", "-lm", "-o", dest / "rust")

        roles = ("vive", "clang", "rust")
        for n in (0, 1, 7, 32, 4096, 65536):
            for label, case in client.cases(n):
                expected = client.expected(case)
                for role in roles:
                    digest = int(run(dest / role, *map(str, case)))
                    assert digest == expected, (kind, role, label, case, digest)
                    controls.append((kind, role, label, case, digest))
                if n in (0, 7):
                    ref = json.loads(run(native, "reference", source, entry, *map(str, case), "--fuel", "1000000"))
                    assert ref == dict(status="ok", result=expected), (kind, case, ref)
                    refs.append((kind, label, case, ref))
        for n in (4096, 65536):
            for label, case in client.cases(n):
                row = dict(kind=kind, n=n, operation=label)
                expected = client.expected(case)
                for role in roles:
                    for scope, root in (("whole", export), ("region", region)):
                        path = dest / f"{role}-{n}-{label}-{scope}.callgrind"
                        digest = int(run("valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no",
                                         "--toggle-collect=" + root, "--callgrind-out-file=" + str(path),
                                         dest / role, *map(str, case)))
                        assert digest == expected, (kind, role, label, case, digest)
                        pid, count, edges = read(path, [region] if scope == "whole" else [])
                        if scope == "whole":
                            edge = edges[region]
                        else:
                            assert count == edge, (kind, n, label, role, count, edge)
                        row[role + "_" + scope] = count
                        profiles.append(dict(kind=kind, n=n, operation=label, role=role, scope=scope,
                                             pid=pid, Ir=count, edges=edges, digest=digest))
                comparisons.append(row)
        print(kind, len(comparisons), flush=True)
    with (out / "paired.tsv").open("w") as file:
        writer = csv.DictWriter(file, list(comparisons[0]), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(comparisons)
    for name, data in (("controls", controls), ("profiles", profiles), ("reference", refs)):
        (out / (name + ".json")).write_text(json.dumps(data) + "\n")
    summary = dict(compiler=run("git", "-C", issuer, "rev-parse", "HEAD").strip(),
                   fixture=run("git", "-C", client.CORE, "rev-parse", "HEAD").strip(),
                   rust=run(rustc, "--version").strip(), cpp=run(cxx, "--version").splitlines()[0],
                   cells=len(comparisons), profiles=len(profiles), matched_edges=len(profiles)//2,
                   controls=len(controls), reference=len(refs))
    (out / "qualification.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(summary)
