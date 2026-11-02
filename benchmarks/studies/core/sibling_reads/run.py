"""Replay the six whole nativeC process clocks for the scoped sibling-read change."""
import argparse
import gzip
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "footprints"))
from objects import ROOT, COMPILER_PATHS, git_files
from functional import outcomes

PINS = {"parent": "9fd6fc95f070f72f298028e613a63e3a1ef3232c",
        "candidate": "29d597ac6753551a722e8fb6c0cc919fcf5bd4ac",
        "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
        "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
CLIENTS = {"static-word": ("bench/static-methods/resident.vive", "resident_word"),
           "static-record": ("bench/static-methods/resident.vive", "resident_other"),
           "resource": ("bench/static-methods/duties.vive", "ticket_id"),
           "worker": ("bench/static-methods/effects.vive", "worker_sum"),
           "chunks": ("spec/examples/storage-chunk-resident-edit.vive", "chunk_edit_case"),
           "resident": ("bench/slice-edit/owners.vive", "edit_case"),
           "fault": ("bench/slice-edit/exception.vive", "fault_case"),
           "wide": ("bench/slice-bound-sort/cached_wide.vive", "wide_rows"),
           "settled": ("bench/slice-bound-sort/cached_word_settlement.vive", "settled_words"),
           "source-control": ("inputs/distinct.vive", "run")}
TIMED = ("resource", "worker", "chunks", "wide", "settled", "source-control")
HISTORICAL = ("parent", "candidate")
SHIPPING = ("before", "after")


def source_core(args):
    if args.source_core:
        return args.source_core.resolve()
    root = args.cache / "programs"
    if not (root / "core/bench/slice-bound-sort/cached_wide.vive").is_file():
        paths = ["core/std", "core/runtime", "core/bench/static-methods", "core/bench/slice-edit",
                 "core/bench/slice-bound-sort", "core/spec/examples"]
        git_files(args.repo, PINS["candidate"], paths, root)
    return root / "core"


def issuer(role, args):
    supplied = getattr(args, role + "_core")
    if supplied:
        core = supplied.resolve()
    else:
        root = args.cache / "issuers" / role
        core = root / "core"
        if not (core / "NativeMain.lean").is_file():
            git_files(args.repo, PINS[role], [*COMPILER_PATHS, "core/RustHostMain.lean"], root)
    native = core / ".lake/build/bin/nativeC"
    rust = core / ".lake/build/bin/nativeRust"
    historical = role in HISTORICAL
    if not native.is_file() or historical and not rust.is_file():
        env = os.environ.copy()
        if historical:
            env["LEAN_CC"] = args.cc
            sysroot = subprocess.check_output([args.lake,"env","lean","--print-prefix"], cwd=core, text=True).strip()
            env["LIBRARY_PATH"] = str(Path(sysroot) / "lib")
        subprocess.run([args.lake, "build", "nativeC", *(["nativeRust"] if historical else [])],
                       cwd=core, env=env, check=True)
    return core, native, rust


def shipping_graph(core, directory):
    for location in ("bench/static-methods", "bench/slice-edit", "bench/slice-bound-sort", "spec/examples", "std"):
        for original in (core / location).rglob("*.vive"):
            target = directory / original.relative_to(core)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(original.read_text().replace("import storage\n", ""))
    for original in (HERE / "inputs").glob("*.vive"):
        target = directory / "inputs" / original.name
        target.parent.mkdir(exist_ok=True)
        target.write_text(original.read_text().replace("import storage\n", ""))


def inputs(graph, role, name, directory):
    path, proc = CLIENTS[name] if name in CLIENTS else (f"inputs/{name}.vive", "run")
    source = HERE / path if role in HISTORICAL and path.startswith("inputs/") else graph / path
    if role in SHIPPING:
        entry = directory / (name + ".vive")
        relative = os.path.relpath(source, entry.parent)
        entry.write_text(("import storage\n" if role == "before" else "") + "import " + relative + "\n")
    else:
        entry = source
    return [entry, proc, "vive_probe", *(["--trust-foreign-module", source] if name in ("wide", "settled") else [])]


def percentiles(samples, left, right):
    rows = []
    for program in TIMED:
        pairs = {}
        for item in samples:
            if item["program"] == program:
                pairs.setdefault(item["block"], {})[item["role"]] = item["wall_ns"]
        ratios = [pair[right] / pair[left] for pair in pairs.values()]
        q1, _, q3 = statistics.quantiles(ratios, n=4, method="inclusive")
        rows.append([program, statistics.median(p[left] for p in pairs.values()),
                     statistics.median(p[right] for p in pairs.values()), statistics.median(ratios),
                     q1, q3, sum(value < 1 for value in ratios)])
    return rows


def sibling_ticks(cpu):
    if cpu is None:
        return None
    fields = next(line.split()[1:] for line in Path("/proc/stat").read_text().splitlines()
                  if line.split()[0] == "cpu" + str(cpu))
    return sum(int(fields[i]) for i in (0, 1, 2, 5, 6, 7))


def run(args, directory):
    data = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))
    if percentiles(data["observations"], *HISTORICAL) != data["summary"]["rows"]:
        raise ValueError("original 288 child clocks do not reproduce their six paired medians")
    core = source_core(args)
    shared = directory / "shipping-source"
    if "shipping" in args.cohorts:
        shipping_graph(core, shared)
    baseline = directory / "original-products"
    baseline.mkdir()
    gold = {}
    for name in TIMED:
        path = baseline / (name + ".c")
        path.write_text(data["outputs"][name])
        gold[name] = outcomes(args.cc, path, core / "runtime", name, baseline)
    result = dict(profile=args.profile, cpu=args.cpu, sibling=args.sibling, original_samples=288,
                  original_summary=data["summary"]["rows"], historical_compiler_bytes=[38955544, 39031992],
                  cohorts={})
    blocks = 24 if args.profile == "original" else 2
    for cohort in args.cohorts:
        roles = HISTORICAL if cohort == "historical" else SHIPPING
        graph = core if cohort == "historical" else shared
        env = dict(os.environ, VIVE_STDLIB=str(graph / "std"))
        commands, checked = {}, {}
        for role in roles:
            sdk, native, rust = issuer(role, args)
            out = directory / role
            out.mkdir()
            sizes, witnesses = {}, {}
            for name in (CLIENTS if cohort == "historical" else TIMED):
                argv = [native, "export", *inputs(graph, role, name, out)]
                commands[name, role] = argv
                body = subprocess.check_output(argv, env=env)
                if cohort == "historical" and body != data["outputs"][name].encode():
                    raise ValueError((role, name, "complete historical C differs"))
                source = out / (name + ".c")
                source.write_bytes(body)
                sizes[name] = len(body)
                if name in TIMED:
                    seen = outcomes(args.cc, source, sdk / "runtime" if (sdk / "runtime").is_dir() else core / "runtime",
                                    name, out)
                    if seen != gold[name]:
                        raise ValueError((role, name, "compiled program differs", seen, gold[name]))
                    witnesses[name] = len(seen)
            if cohort == "historical":
                for name, expected in data["rust"].items():
                    body = subprocess.check_output([rust, "export", graph / "bench/static-methods/scalar.vive", name],
                                                   env=env)
                    if body != expected.encode():
                        raise ValueError((role, name, "complete Rust export differs"))
                    sizes[name] = len(body)
            admissions = {}
            for name in ("siblings", "overlap"):
                probe = subprocess.run([native, "export", *inputs(graph, role, name, out)],
                                       env=env, capture_output=True)
                admitted = probe.returncode == 0
                if admitted != (name == "siblings" and role != "parent"):
                    raise ValueError((role, name, probe.returncode, probe.stderr.decode()))
                admissions[name] = dict(admitted=admitted, output_bytes=len(probe.stdout))
            checked[role] = dict(revision=PINS[role], compiler_bytes=native.stat().st_size,
                                 output_bytes=sizes, full_host_histories=witnesses, admissions=admissions)
        guest = {}
        if args.guest_counts:
            sys.path.insert(0,str(HERE.parent / "methods"))
            from phase import count
            for role in roles:
                out = directory / role
                guest[role] = {}
                for name in TIMED:
                    emitted, ir = count(commands[name, role], out, "ir-" + name, env)
                    if emitted != (out / (name+".c")).read_bytes():
                        raise ValueError((role,name,"counted compiler returned different C"))
                    guest[role][name] = ir
        for name in TIMED:
            for role in roles:
                subprocess.run(commands[name, role], env=env, check=True, stdout=subprocess.DEVNULL)
        randomizer = random.Random(8255)
        samples = []
        for block in range(blocks):
            programs = list(TIMED)
            randomizer.shuffle(programs)
            for name in programs:
                before = sibling_ticks(args.sibling)
                for role in (roles if block % 2 == 0 else roles[::-1]):
                    start = time.perf_counter_ns()
                    subprocess.run(commands[name, role], env=env, check=True, stdout=subprocess.DEVNULL)
                    samples.append(dict(block=block, program=name, role=role, wall_ns=time.perf_counter_ns()-start))
                after = sibling_ticks(args.sibling)
                for item in samples[-2:]:
                    item["sibling_ticks"] = after-before if before is not None else None
        result["cohorts"][cohort] = dict(roles=checked, samples=samples, paired=percentiles(samples, *roles), guest_instructions=guest)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--profile", choices=("bounded", "original"), default="bounded")
    p.add_argument("--cohorts", nargs="+", choices=("historical", "shipping"), default=["historical", "shipping"])
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/sibling-reads")
    p.add_argument("--source-core", type=Path)
    for role in PINS:
        p.add_argument("--"+role+"-core", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--cpu", type=int)
    p.add_argument("--sibling", type=int)
    p.add_argument("--guest-counts", action="store_true", help="also count the six complete compiler processes with Callgrind")
    p.add_argument("--products", type=Path)
    p.add_argument("--out", "--output", type=Path)
    args = p.parse_args()
    if sys.platform != "linux":
        p.error("the whole compiler clock requires Linux CPU placement")
    if args.cpu is None:
        args.cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {args.cpu})
    start = time.perf_counter()
    with tempfile.TemporaryDirectory() as temp:
        product_dir = (args.products or Path(temp)).resolve()
        product_dir.mkdir(parents=True, exist_ok=True)
        report = run(args, product_dir)
    report["study_seconds"] = time.perf_counter()-start
    content = json.dumps(report, indent=2)+"\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(content)
    else:
        print(content,end="")
