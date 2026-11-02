#!/usr/bin/env python3
"""Profile the prepared owning cached-key suffix with the original Rust client."""
import argparse
from functools import lru_cache
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent / "cached_key_sort"))
import products

SOURCES = {
    "original": "6f3b6d8bb69ee62a2586ef93ab2ea40697bfe3d2",
    "selected-merge": "de993c9d62255735b49a31d6893507be70d4ccd5",
    "dense": "1746d6ff753ca0331e9cc54587c30997acf74713",
}
EVENTS = "Ir Dr Dw I1mr D1mr D1mw ILmr DLmr DLmw Bc Bcm Bi Bim".split()
MASK = (1 << 64) - 1
GEOMETRY = ["--I1=32768,8,64", "--D1=49152,12,64", "--LL=276824064,33,64"]


@lru_cache
def expected(n, shape):
    words = []
    for i in range(n):
        if shape == 2:
            key = (i * 11939 + 17) % 97
        else:
            x = ((i ^ (i >> 30)) * 13787848793156543929) & MASK
            x = ((x ^ (x >> 27)) * 10723151780598845931) & MASK
            key = x ^ (x >> 31)
        words.append(((key << 32) | i) & MASK)
    digest = 7
    for word in sorted(words, key=lambda word: word >> 32):
        digest = (digest * 33 + word) & MASK
    return digest


def profile_header(lines):
    fields = {line.split(":", 1)[0]: line.split(":", 1)[1].strip() for line in lines
              if line.startswith(("creator:", "pid:", "cmd:", "events:", "totals:"))}
    events = fields["events"].split()
    if events != EVENTS:
        raise ValueError(("Callgrind event order", events))
    counts = dict(zip(events, map(int, fields["totals"].split()), strict=True))
    return dict(pid=int(fields["pid"]), command=fields["cmd"].split(), creator=fields["creator"],
                caches=[line[6:] for line in lines if line.startswith(("desc: I1 cache:", "desc: D1 cache:", "desc: LL cache:"))],
                counts=counts)


def archived():
    records = json.loads(gzip.decompress((HERE / "history.json.gz").read_bytes()))
    rows = []
    for record in records:
        row = record["qualified"]
        n, shape, arm = row["n"], row["shape"], row["arm"]
        parsed = profile_header(record["header"])
        witness = expected(n, shape)
        if (row["digest"] != witness or int(record["stdout"]) != witness or
            parsed["counts"] != row["events"] or record["provider"] != SOURCES[record["treatment"]] or
            parsed["command"][1:] != [arm, str(n), "0", str(shape), "0", "cached"]):
            raise ValueError(("original marked call", record["treatment"], n, shape, arm))
        rows.append(dict(treatment=record["treatment"], n=n, shape=shape, arm=arm, digest=witness, **parsed))
    return rows


def selected_provider(args, root):
    original = product(args, "original")
    template = Path(original["client"]).parent / "provider"
    core = products.sdk(args, "old")
    fixture = products.source(args, "indirect", "old", root / "source")
    subprocess.run(["git", "apply", "--whitespace=nowarn", HERE / "selected-merge.patch"],
                   cwd=root / "source", env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(root)), check=True)
    native = root / "native"
    env = dict(os.environ, VIVE_STDLIB=str(root / "source/core/std"))
    products.command([core / ".lake/build/bin/nativeOwn", fixture / "host.vive", fixture / "host.api", "/dev/null", native], env)
    for name in ("manifest.json", "own_layout.h", "geometry.c"):
        if (native / name).read_bytes() != (template / "native" / name).read_bytes():
            raise ValueError(("selected owning ABI", name))
    api = template / "api.rs"
    owned = dict(os.environ, VIVE_HOST_OWNED_API=str(api))
    archive = root / "libvive_host_owned.a"
    objects, changed = [], []
    for unit in sorted(native.glob("*.c")):
        if unit.name == "geometry.c":
            continue
        obj = template / (unit.stem + ".o")
        if unit.read_bytes() != (template / "native" / unit.name).read_bytes():
            changed.append(unit.name)
            obj = root / (unit.stem + ".o")
            products.command([args.cc, "-std=c11", *products.FLAGS, "-I", core / "runtime", "-c", unit, "-o", obj])
        objects.append(obj)
    products.command(["ar", "rcs", archive, *objects])
    witnesses = {}
    for name, source in (("owning_client", fixture / "host_client.rs"),
                         ("refused_cuts", products.HERE / "refused.rs")):
        client = root / name
        products.command([args.rustc, "--edition=2024", "-O", "-Clinker=" + args.cc, source,
                          "-L", "native=" + str(root), "-l", "static=vive_host_owned", "-o", client], owned)
        witnesses[name] = products.command([client])
        if witnesses[name] != original["checks"][name]:
            raise ValueError(("selected provider outcome", name, witnesses[name]))
    return archive, owned, dict(**witnesses, reissued_units=len(list(native.glob("*.c"))), changed_units=changed)


def product(args, treatment):
    root = args.cache / "products" / treatment
    receipt = root / "product.json"
    if receipt.exists():
        return json.loads(receipt.read_text())
    root.mkdir(parents=True, exist_ok=True)
    if treatment == "cpp":
        fixture = products.driver_source(args)
        meter = root / "meter.o"
        products.command([args.cc, "-std=c11", *products.FLAGS, "-c", HERE / "cpp_meter.c", "-o", meter])
        client = root / "client"
        products.command([args.cxx, "-std=c++20", *products.FLAGS, fixture / "cached_clock.cpp", meter, "-o", client])
        data = dict(provider=products.ADAPTIVE, client=str(client), checks="The original C++ caller checks every sorted word and projection count.")
        receipt.write_text(json.dumps(data, indent=2) + "\n")
        return data
    issued = root / "provider"
    if treatment == "selected-merge":
        archive, owned, checks = selected_provider(args, issued)
    else:
        issuer = treatment if treatment in ("before", "after") else "old"
        source = {"original": "indirect", "dense": "dense"}.get(treatment, "current")
        archive, owned, checks = products.provider(args, issuer, source, issued)
    files = [products.FIXTURE + "/" + name for name in ("stable_meter.rs", "select_meter.c", "order_inputs.rs")]
    products.git_files(args.repo, products.SOURCES["indirect"], files, issued / "source")
    fixture = issued / "source" / products.FIXTURE
    meter = root / "meter.o"
    products.command([args.cc, "-O3", "-c", fixture / "select_meter.c", "-o", meter])
    client = root / "client"
    products.command([args.rustc, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker=" + args.cc,
                      fixture / "stable_meter.rs", "-L", "native=" + str(archive.parent), "-l", "static=vive_host_owned",
                      "-Clink-arg=" + str(meter), "-o", client], owned)
    data = dict(provider=SOURCES.get(treatment) or products.ISSUERS[treatment], client=str(client), checks=checks)
    receipt.write_text(json.dumps(data, indent=2) + "\n")
    return data


def measure(args, subjects):
    args.profiles.mkdir(parents=True, exist_ok=True)
    shapes = [(4096, 2), (4096, 3), (65536, 2), (65536, 3)] if args.full else [(4096, 2)]
    rows = []
    for treatment, subject in subjects.items():
        for n, shape in shapes:
            for arm in (["cpp"] if treatment == "cpp" else args.arms):
                prefix = args.profiles / f"{treatment}-{n}-{shape}-{arm}"
                dump = prefix.with_suffix(".callgrind")
                argv = [args.valgrind, "--tool=callgrind", "--instr-atstart=no", "--cache-sim=yes", "--branch-sim=yes",
                        *GEOMETRY, "--callgrind-out-file=" + str(dump), subject["client"], arm, str(n), "0", str(shape), "0", "cached"]
                child = subprocess.run(argv, text=True, capture_output=True, check=True)
                prefix.with_suffix(".stdout").write_text(child.stdout)
                prefix.with_suffix(".stderr").write_text(child.stderr)
                parsed = profile_header(dump.read_text().splitlines())
                if int(child.stdout) != expected(n, shape) or parsed["command"] != list(map(str, argv[-7:])):
                    raise ValueError(("marked child output", treatment, n, shape, arm))
                rows.append(dict(treatment=treatment, n=n, shape=shape, arm=arm, digest=int(child.stdout), **parsed))
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/cached-key-locality")
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--old-core", type=Path)
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--cxx", default="clang++-18")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--lake", default="lake")
    p.add_argument("--valgrind", default="valgrind")
    p.add_argument("--cpu", type=int)
    p.add_argument("--profiles", type=Path)
    p.add_argument("--subjects", type=Path, help="run previously linked TREATMENT/client binaries")
    p.add_argument("--treatments", nargs="+", choices=[*SOURCES, "before", "after", "cpp"], default=list(SOURCES))
    p.add_argument("--arms", nargs="+", choices=["vive", "rust"], default=["rust", "vive"])
    p.add_argument("--full", action="store_true", help="run all four original size/distribution pairs per selected treatment")
    p.add_argument("--shipping", action="store_true", help="measure both shipping issuers with Rust and the original C++ cached-clock control")
    p.add_argument("--regrade", action="store_true", help="independently check every archived output and all 312 event totals")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.shipping:
        args.treatments = ["before", "after", "cpp"]
    if args.regrade:
        rows, subjects = archived(), {}
    else:
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        args.cache = args.cache.resolve()
        args.profiles = (args.profiles or args.cache / "profiles").resolve()
        if args.subjects:
            subjects = {s: dict(client=str((args.subjects / s / "client").resolve())) for s in args.treatments}
        else:
            if not products.command([args.rustc, "--version"]).startswith("rustc 1.88.0 "):
                p.error("select the original Rust 1.88.0 compiler with --rustc")
            subjects = {s: product(args, s) for s in args.treatments}
        rows = measure(args, subjects)
    result = dict(mode="original-regrade" if args.regrade else "full" if args.full else "bounded",
                  subjects=subjects, marked_children=len(rows), event_fields=len(rows)*len(EVENTS), rows=rows)
    data = (json.dumps(result, indent=2) + "\n").encode()
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(gzip.compress(data, mtime=0) if args.out.suffix == ".gz" else data)
    print(json.dumps({k: result[k] for k in ("mode", "marked_children", "event_fields")}))


if __name__ == "__main__":
    main()
