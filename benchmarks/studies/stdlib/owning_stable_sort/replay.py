"""Count instructions around the public owning stable_child call and its prepared native controls."""
import argparse
from functools import cache
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ARCHIVED = {
    "direct": "scoped-stable-cost",
    "indirect": "indirect-stable-cost-v2",
    "natural": "natural-stable-cost",
}
MASK = (1 << 64) - 1


def read(name):
    return json.loads(gzip.decompress((HERE / name).read_bytes()))


@cache
def expected(n, cut, shape, reverse):
    def tagged(i):
        if shape == 3:
            rank = ((i ^ (i >> 30)) * 13_787_848_793_156_543_929) & MASK
            rank = ((rank ^ (rank >> 27)) * 10_723_151_780_598_845_931) & MASK
            rank ^= rank >> 31
        else:
            rank = (i, n - i, (i * 11939 + 17) % 97, 0, min(i, n - i), 17)[shape]
        return ((rank << 32) | i) & MASK

    words = [tagged(i) for i in range(n)]
    words[cut:] = sorted(words[cut:], key=lambda value: value >> 32, reverse=bool(reverse))
    digest = 7
    for value in words:
        digest = (digest * 33 + value) & MASK
    return digest


def compiler(args, role, spec):
    supplied = getattr(args, (role if role in ("before", "after") else "historical") + "_core")
    if supplied:
        return supplied.resolve()
    revision = spec["compiler_witness"]
    directory = args.cache / "issuers" / revision
    sdk = directory / "core"
    if not (sdk / ".lake/build/bin/nativeOwn").is_file():
        directory.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryFile() as bundle:
            subprocess.run(["git", "-C", args.repo, "archive", revision, "core"],
                           stdout=bundle, check=True)
            bundle.seek(0)
            subprocess.run(["tar", "-xf", "-", "-C", directory], stdin=bundle, check=True)
        subprocess.run([args.lake, "build", "nativeOwn"], cwd=sdk, check=True)
    return sdk


def build(args, role, graph):
    spec = graph["roles"][role]
    directory = args.cache / "providers" / role
    sdk = compiler(args, role, spec)
    report = directory / "functional.json"
    if report.is_file():
        return directory, json.loads(report.read_text())
    directory.mkdir(parents=True, exist_ok=True)
    source = directory / "source"
    for path, blob in spec["files"].items():
        target = source / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(graph["git_blobs"][blob])
    fixture = source / "core/bench/slice-bound-sort"
    native = directory / "native"
    subprocess.run([sdk / ".lake/build/bin/nativeOwn", fixture / "host.vive",
                    fixture / "host.api", "/dev/null", native], check=True)
    geometry = directory / "geometry"
    subprocess.run([args.cc, "-std=c11", "-O2", "-I", sdk / "runtime",
                    native / "geometry.c", "-o", geometry], check=True)
    geometry_file = native / "geometry.txt"
    geometry_file.write_bytes(subprocess.check_output([geometry]))
    api = directory / "api.rs"
    subprocess.run([sys.executable, source / "core/tools/host_owned/render_rust.py",
                    "--thread-neutral-provider", native / "manifest.json", geometry_file, api], check=True)
    env = dict(os.environ, VIVE_HOST_OWNED_API=str(api))

    def rust(source_file, library, program, extra):
        subprocess.run([args.rustc, "--edition=2024", "-O", "-Clinker=" + args.cc,
                        source_file, "-L", "native=" + str(library), "-l", "static=vive_host_owned",
                        *extra, "-o", program], env=env, check=True)

    witness = {}
    flavors = {
        "release": (["-O3", "-march=x86-64-v3"], []),
        "fatal": (["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"],
                  ["-Clink-arg=-fsanitize=address,undefined", "-Clink-arg=-no-pie"]),
    }
    for name, (flags, link) in flavors.items():
        flavor = directory / name
        flavor.mkdir(exist_ok=True)
        objects = []
        for unit in sorted(native.glob("*.c")):
            if unit.name == "geometry.c":
                continue
            obj = flavor / (unit.stem + ".o")
            subprocess.run([args.cc, "-std=c11", *flags, "-I", sdk / "runtime",
                            "-c", unit, "-o", obj], check=True)
            objects.append(obj)
        subprocess.run(["ar", "rcs", flavor / "libvive_host_owned.a", *objects], check=True)
        client = flavor / "client"
        rust(fixture / "host_client.rs", flavor, client, link)
        witness[name] = subprocess.check_output([client], text=True).strip()
    if witness["release"] != witness["fatal"]:
        raise ValueError(("The original release and sanitizer histories differ", role, witness))

    meter = directory / "meter.o"
    subprocess.run([args.cc, "-O3", "-c", fixture / "select_meter.c", "-o", meter], check=True)
    link = ["-Ctarget-cpu=x86-64-v3", "-Clink-arg=" + str(meter)]
    rust(fixture / "stable_meter.rs", directory / "release", directory / "client", link)
    if role == "after":
        cpp = directory / "stable.o"
        subprocess.run([args.cxx, "-O3", "-march=x86-64-v3", "-std=c++17", "-c",
                        HERE / "stable.cpp", "-o", cpp], check=True)
        text = (fixture / "stable_meter.rs").read_text().replace(
            "fn select_start();", "fn cpp_stable_child(data: *mut u64, length: usize, reverse: bool); fn select_start();")
        text = text.replace("child.sort_by(cmp);", "unsafe { cpp_stable_child(child.as_mut_ptr(), child.len(), reverse != 0); }")
        cpp_meter = fixture / "cpp_meter.rs"
        cpp_meter.write_text(text)
        rust(cpp_meter, directory / "release", directory / "cpp-client",
             [*link, "-Clink-arg=" + str(cpp), "-Clink-arg=-lstdc++"])
    report.write_text(json.dumps(witness) + "\n")
    return directory, witness


def profile(args, role, arm, program, rows):
    result = []
    directory = args.cache / "profiles" / role
    directory.mkdir(parents=True, exist_ok=True)
    for row in rows:
        n, cut, shape, reverse = (row[key] for key in ("n", "cut", "shape", "reverse"))
        output = directory / f"{n}-{shape}-{cut}-{reverse}-{arm}.callgrind"
        digest = expected(n, cut, shape, reverse)
        if digest != row["digest"]:
            raise ValueError(("Original tagged-word digest changed", row))
        argv = [program, "rust" if arm == "cpp" else arm, *map(str, (n, cut, shape, reverse))]
        actual = int(subprocess.check_output(["valgrind", "--tool=callgrind", "--instr-atstart=no",
                    "--callgrind-out-file=" + str(output), *argv], stderr=subprocess.DEVNULL))
        if actual != digest:
            raise ValueError((role, arm, row, actual))
        instructions = int(next(line.split()[1] for line in output.read_text().splitlines()
                                if line.startswith("totals:")))
        if instructions <= 0:
            raise ValueError(("Empty instruction region", role, arm, row))
        result.append(dict(role=role, arm=arm, n=n, cut=cut, shape=shape, reverse=reverse,
                           digest=digest, Ir=instructions))
    return result


def collect(args):
    graph = read("sources.json.gz")
    original = read("original.json.gz")
    treatments = list(ARCHIVED) if args.treatment == "all" else [args.treatment]
    rows = original[treatments[0]]["rows"]
    if args.profile == "bounded":
        rows = [row for row in rows if row["n"] == 4096 and
                (row["shape"], row["cut"], row["reverse"]) in ((3, 2048, 0), (4, 0, 1))]
    captures = []
    witnesses = {}
    roles = []
    if "historical" in args.cohorts:
        roles.extend(treatments)
    if "shipping" in args.cohorts:
        roles.extend(("before", "after"))
    for role in roles:
        directory, witnesses[role] = build(args, role, graph)
        arms = ("vive", "rust") if role in ARCHIVED else (("vive",) if role == "before" else ("vive", "rust", "cpp"))
        for arm in arms:
            program = directory / ("cpp-client" if arm == "cpp" else "client")
            captures.extend(profile(args, role, arm, program, rows))
    if "recovered" in args.cohorts:
        for role in treatments:
            program = args.archived_products / ARCHIVED[role] / "client"
            for arm in ("vive", "rust"):
                captures.extend(profile(args, "recovered/" + role, arm, program, rows))
    return dict(profile=args.profile, treatment=args.treatment, rows=len(rows), functional=witnesses,
                records=captures, cpu=args.cpu)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--treatment", choices=[*ARCHIVED, "all"], default="all")
    p.add_argument("--profile", choices=["bounded", "original"], default="bounded")
    p.add_argument("--cohorts", nargs="+", choices=["historical", "shipping", "recovered"],
                   default=["historical", "shipping"])
    p.add_argument("--archived-products", type=Path)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/owning-stable-sort")
    p.add_argument("--repo", type=Path, default=ROOT)
    for role in ("historical", "before", "after"):
        p.add_argument("--" + role + "-core", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--cc", default="clang")
    p.add_argument("--cxx", default="clang++")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--lake", default="lake")
    p.add_argument("--out", "--output", type=Path)
    args = p.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    started = time.monotonic()
    result = collect(args)
    result["study_seconds"] = time.monotonic() - started
    text = json.dumps(result, separators=(",", ":")) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")
