"""Run an original owning collection client inside the historical glibc observer."""
import argparse
import csv
import io
import json
import os
from pathlib import Path
import platform
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "benchmarks/studies/runtime"))
from common import HISTORY, Native, history
from collection_counters import heap_counts

SHARED = HISTORY / "owned-vector"
REGISTRY = ROOT / "benchmarks/coverage/stdlib-allocation.json"
PRIORITY_RUNTIME = "6fb4741b503f863aa42b873804904ff7a413e3b0"
COMPACT_PREVIOUS = "227911e81"
BOXED_SLICES = {"vector-cursor-slice": "Box::new([x, x ^ 90])",
                "deque-transfer": "Box::new([tag,tag^90])"}
TARGET = ["-march=x86-64-v3"] if platform.machine() == "x86_64" else []
RUST_TARGET = ["-Ctarget-cpu=x86-64-v3"] if TARGET else []


def git_file(revision, path):
    cache = os.getenv("VIVE_BENCH_HISTORY_DIR")
    if cache:
        return (Path(cache) / revision / path).read_text()
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{revision}:{path}"], text=True)


def workload_rows(record, full):
    revision, path = record["evidence"][0].split(":", 1)
    table = ROOT / record.get("retained_table", path)
    content = table.read_text() if table.exists() else git_file(revision, path)
    cases = {}
    for row in csv.DictReader(io.StringIO(content), delimiter="\t"):
        n = int(row.get("n", row.get("records")))
        mode = int(row.get("mode", row.get("reserved")))
        kind = row.get("kind", row.get("case", "owned_run"))
        arm = row.get("arm", row.get("app"))
        cases.setdefault((kind, n, mode), {})[arm] = row
    minimum = min(n for _, n, _ in cases)
    return {key: rows for key, rows in sorted(cases.items()) if full or key[1] == minimum}


def model_for(family):
    if family == "owned-vector":
        model = history("owned_vector_model", "owned-vector/run.py")
        return lambda _kind, n, _mode: (model.oracle(n), n)
    if family == "sequence-shrink":
        sys.path.insert(0, str(HISTORY / family))
        model = history("sequence_shrink_model", "sequence-shrink/measure.py")
        return lambda kind, n, mode: (model.expected(kind, n, mode)[0],
                                      model.expected(kind, n, mode)[1] if kind.endswith("owner") else 0)
    source = "vector-search" if family == "priority-algorithms" else family
    model = history("collection_model", source + "/measure.py")
    if hasattr(model, "model"):
        def paired(kind, n, mode):
            digest, made = model.model(n, mode)
            return digest, made if kind.endswith("owner") else 0
        return paired

    def lifecycle(kind, n, mode):
        if family == "borrowed-tree":
            payloads = (3 if kind == "borrowed_map" else 2) * n
        elif family == "linked-list":
            payloads = n + (n // 2 if kind == "list_ends" else 0)
        elif family == "ordered-entry":
            payloads = 3 * n + model.hit_count(kind, n)
        elif family == "ordered":
            payloads = n + n // 2 if kind == "ordered_map" else 0
        elif family == "vector-shifts":
            payloads = 2 * n
        elif family in {"vector-search", "priority-algorithms"}:
            payloads = 2 * n if kind == "search_owners" else 0
        else:
            payloads = n if kind.endswith("owners") else 0
        return model.digest(kind, n, mode), payloads
    return lifecycle


def client(family, kind, scratch):
    source = HISTORY / family
    if family == "sequence-shrink":
        check = history("sequence_shrink_fixture", "sequence-shrink/check.py")
        _, container, payload = kind.split("_")
        directory = scratch / kind
        directory.mkdir()
        check.fixture(directory, container, payload)
        entry = directory / "workload.vive"
        entry.write_text((source / "lifecycle.vive.in").read_text()
                         .replace("@FAMILY@", container).replace("@KIND@", kind))
        return entry, kind, source / "clock", "run_" + kind
    if family == "deque-swap":
        directory = scratch / "core/bench/deque-swap"
        if not directory.exists():
            directory.mkdir(parents=True)
            std = directory.parents[1] / "std"
            std.mkdir()
            module = HISTORY.parent / "std/owned_deque.vive"
            (std / module.name).write_text(module.read_text() + "\n" +
                                           (source / "full-swap-control.vive.inc").read_text())
            shutil.copyfile(source / "workload.vive", directory / "workload.vive")
        return directory / "workload.vive", kind, source / "clock", "run_" + kind
    if family == "owned-vector":
        return source / "workload.vive", kind, source / "records", "run_owned_vector"
    if family == "priority-algorithms" or (family == "compact-finish" and kind.startswith("dedup")):
        source = HISTORY / ("vector-search" if family == "priority-algorithms" else "vector-dedup")
    if (source / (kind + ".vive")).exists():
        return source / (kind + ".vive"), kind + "_run", source / "controls", "run_" + kind
    return source / "workload.vive", kind, source / "clock", "run_" + kind


def checked_module(revision, path, root):
    destination = root / path
    if destination.exists():
        return destination
    destination.parent.mkdir(parents=True, exist_ok=True)
    source = git_file(revision, path).removeprefix("import storage\n")
    destination.write_text(source)
    for line in source.splitlines():
        if line.startswith("import ") and line.endswith(".vive"):
            dependency = posixpath.normpath(posixpath.join(posixpath.dirname(path), line.removeprefix("import ")))
            checked_module(revision, dependency, root)
    return destination


def earlier_client(family, kind, source, scratch):
    if family == "linked-list" and kind == "list_transfer":
        return checked_module("38fa3de24", "core/bench/linked-list/list_transfer.vive", scratch / "original-list")
    if family != "sequence-shrink" or kind.startswith("seq_deque"):
        return None
    root = scratch / "original-shrink"
    container = kind.split("_")[1]
    module = {"vector": "vector_transfer", "heap": "binary_heap"}[container]
    library = checked_module("ab051bcc4", f"core/std/{module}.vive", root)
    directory = root / "core/bench/sequence-shrink" / kind
    directory.mkdir(parents=True, exist_ok=True)
    # The original generated fixture differs only in which checked stdlib it imports.
    trace = (source.parent / (container + ".vive")).read_text().splitlines(keepends=True)
    trace[0] = "import " + os.path.relpath(library, directory) + "\n"
    (directory / (container + ".vive")).write_text("".join(trace))
    target = directory / "workload.vive"
    shutil.copyfile(source, target)
    return target


def composed_rotate(scratch, source):
    directory = scratch / "composed/bench/deque-rotate"
    if not directory.exists():
        directory.mkdir(parents=True)
        (directory.parents[1] / "std").symlink_to(HISTORY.parent / "std")
        for path in source.parent.glob("*.vive"):
            shutil.copyfile(path, directory / path.name)
        shutil.copyfile(source.parent / "composed.vive", directory / "rotate_method.vive")
    return directory / source.name


def occupied_swap(scratch):
    directory = scratch / "occupied/bench/deque-swap"
    if not directory.exists():
        directory.mkdir(parents=True)
        std = directory.parents[1] / "std"
        std.mkdir()
        base = git_file("08f18c817", "core/std/owned_deque.vive")
        # Native.entry supplies the legacy builtin import at the old checked root.
        body = base.removeprefix("import storage\n") + (HERE / "occupied-deque.vive.inc").read_text()
        (std / "owned_deque.vive").write_text(body)
        (directory / "workload.vive").write_text(git_file("9b94ea415", "core/bench/deque-swap/workload.vive"))
    return directory / "workload.vive"


def selected_occupied(build, kind, source):
    name = "occupied_" + kind
    argv = [build.bins / "nativeC", "export", build.entry(name, source), kind, "vive_" + name]
    result = subprocess.run(list(map(str, argv)), capture_output=True, text=True)
    if result.returncode:
        diagnostic = (result.stderr or result.stdout).strip()
        if "slots.swap" not in diagnostic:
            raise RuntimeError(diagnostic)
        return None, dict(status="refused", instruction="slots.swap", diagnostic=diagnostic.split(": ")[-1])
    unit = build.out / (name + ".c")
    unit.write_text(result.stdout)
    return build.object(unit, name, flags=["-DVIVE_OBSERVE=0", *TARGET]), dict(status="accepted")


def archived_occupied(build, kind):
    directory = build.out / "archived-occupied"
    directory.mkdir(exist_ok=True)
    for name in ("values.h", "allocation.h"):
        header = directory / name
        if not header.exists():
            header.write_text(git_file("08f18c817", "core/runtime/" + name))
    unit = directory / (kind + ".c")
    shutil.copyfile(HERE / "occupied-exports" / unit.name, unit)
    return build.object(unit, kind + "-archived-occupied", flags=["-DVIVE_OBSERVE=0", *TARGET])


def historical_search(build, kind, variant):
    # These are the actual two archived emitted units, with their own runtime.
    directory = build.out / "projected-search"
    directory.mkdir(exist_ok=True)
    for name in ("values.h", "allocation.h"):
        path = directory / name
        if not path.exists():
            path.write_text(git_file(PRIORITY_RUNTIME, "core/runtime/" + name))
    stem = f"{kind}-{variant}"
    unit = directory / (stem + ".c")
    shutil.copyfile(HERE / "projected_search" / unit.name, unit)
    return build.object(unit, stem, flags=["-DVIVE_OBSERVE=0", *TARGET])


def compact_control(build, kind, previous):
    arm = "archived-previous" if previous else "archived-checked"
    directory = build.out / arm
    directory.mkdir(exist_ok=True)
    released = HISTORY / "compact-finish/guards/sources"
    for name in ("values.h", "allocation.h"):
        header = directory / name
        if not header.exists():
            header.write_text(git_file(COMPACT_PREVIOUS, "core/runtime/" + name) if previous else
                              (released / name).read_text())
    source = (HERE / "compact-previous" if previous else released / "vive") / (kind + ".c")
    unit = directory / source.name
    shutil.copyfile(source, unit)
    return arm, build.object(unit, kind + "-" + arm, flags=["-DVIVE_OBSERVE=0", *TARGET])


def boxed_slice(build, family, source):
    # The original fixed-array Box carries only a pointer. Unsizing it retains
    # the same two-word allocation and values but carries length with the pointer.
    make = BOXED_SLICES[family]
    text = source.read_text()
    if text.count(make) != 1:
        raise ValueError(f"expected one fixed-array owner constructor in {source}")
    unit = build.out / "boxed_slice.rs"
    unit.write_text(text.replace(make, "(" + make + " as Box<[u64]>)"))
    return build.rust_library(unit, "boxed_slice", flags=RUST_TARGET)


def historical_counts(row):
    names = {"allocations": "allocations", "frees": "frees", "releases": "frees", "resizes": "live_reallocs",
             "reallocations": "live_reallocs", "size16": "allocations_16_bytes", "sixteen_byte": "allocations_16_bytes",
             "16_byte_allocations": "allocations_16_bytes", "malloc": "malloc", "calloc": "calloc",
             "initial_realloc": "initial_reallocs", "realloc_null": "initial_reallocs"}
    counts = {name: int(row[field]) for field, name in names.items() if field in row}
    if "allocations" not in counts:
        counts["allocations"] = sum(counts[key] for key in ("malloc", "calloc", "initial_reallocs"))
    return counts


def physical_program(build, arm, kind, symbol, body, observer):
    name = kind + "-" + arm
    driver = build.object(SHARED / "driver.c", name + "-driver",
                          flags=["-DKERNEL=" + symbol, "-DOWNED_ALLOC_AUDIT=1", *TARGET])
    return build.link(name, [driver, observer, body], cpp=arm == "cpp")


def refusal_program(build, kind, symbol, body, observer):
    name = kind + "-refusal"
    driver = build.object(HERE / "refusal.c", name + "-driver",
                          flags=["-DKERNEL=" + symbol, "-I", SHARED, *TARGET])
    wraps = ["-Wl,--wrap=__libc_" + name for name in ("malloc", "calloc", "realloc")]
    return build.link(name, [driver, observer, body, *wraps])


def reference_refusal(build, source, proc, kind, n, mode, denied):
    argv = [build.bins / "nativeC", "reference", build.entry(kind, source), proc,
            n, mode, "--deny-allocation", denied, "--fuel", 2000000]
    ref = subprocess.run(list(map(str, argv)), capture_output=True, text=True)
    if ref.returncode == 0:
        return json.loads(ref.stdout)
    diagnostic = (ref.stderr or ref.stdout).strip()
    fault = re.fullmatch(r"(.+):(\d+): fault in (?:value )?procedure '([^']+)'", diagnostic)
    if not fault:
        raise RuntimeError(diagnostic)
    return dict(status="fault", result=None, source=Path(fault[1]).name,
                line=int(fault[2]), procedure=fault[3])


def refusals(build, program, source, proc, kind, mode, model, recorded=None):
    rows = []
    for n in (0, 4):
        accepted = build.run([program, n, mode, -1])
        digest, ok, attempts = map(int, accepted.stdout.split())
        expected, owners = model(kind, n, mode)
        if not ok or digest != expected:
            raise ValueError(f"{kind}({n}, {mode}): expected {expected}, got {accepted.stdout}")
        if recorded is not None and recorded[kind, n, mode, -1] != dict(status="ok", result=expected):
            raise ValueError(f"original checked reference disagrees on {kind}({n}, {mode})")
        counts = heap_counts(accepted, expected, owners)
        rows.append(dict(records=n, mode=mode, denied=-1, status="ok", attempts=attempts, **counts))
        for denied in sorted({0, (attempts - 1) // 2, attempts - 1}) if n and attempts else ():
            ref = (recorded[kind, n, mode, denied] if recorded is not None else
                   reference_refusal(build, source, proc, kind, n, mode, denied))
            result = build.run([program, n, mode, denied])
            digest, ok, attempted = map(int, result.stdout.split())
            if bool(ok) != (ref["status"] == "ok") or ref["result"] != (digest if ok else None) or attempted <= denied:
                raise ValueError(f"{kind} refusal {denied}: native {result.stdout.strip()}, reference {ref}")
            counts = heap_counts(result, digest)
            del counts["expected_payloads"]
            rows.append(dict(records=n, mode=mode, denied=denied, status=ref["status"],
                             public_ok=bool(ok), reference=ref, attempts=attempted, **counts))
    return rows


def run(args, directory):
    family = args.family
    record = next(row for row in json.loads(REGISTRY.read_text()) if row["id"] == "stdlib-allocation-" + family)
    cases = workload_rows(record, args.full)
    model = model_for(family)
    directory.mkdir(parents=True, exist_ok=True)
    issuers = {"vive": args.core} if not args.before_core else {"after": args.core, "before": args.before_core}
    builds = {}
    observers = {}
    for arm, core in issuers.items():
        out = directory / arm
        out.mkdir(exist_ok=True)
        builds[arm] = b = Native(core, out, args)
        observers[arm] = b.object(SHARED / "alloc_audit.c", "heap-observer", flags=["-DOWNED_AUDIT_HEAP", *TARGET])
    stock = next(iter(builds.values()))
    observer = next(iter(observers.values()))
    controls, measured, denied, old_rows, admission = {}, [], [], [], []
    for kind in sorted({key[0] for key in cases}):
        source, proc, control, stock_symbol = client(family, kind, directory)
        earlier = earlier_client(family, kind, source, directory)
        programs = {}
        modes = sorted({mode for k, _, mode in cases if k == kind})
        for arm, suffix in (("rust", ".rs"), ("cpp", ".cpp")):
            path = control.with_suffix(suffix)
            if not path.exists():
                continue
            if path not in controls:
                stem = f"control{len(controls)}"
                controls[path] = (stock.rust_library(path, stem, flags=RUST_TARGET) if arm == "rust"
                                  else stock.object(path, stem, cpp=True, flags=TARGET))
            programs[arm] = physical_program(stock, arm, kind, stock_symbol, controls[path], observer)
        if family in BOXED_SLICES and kind.endswith("owner"):
            variant = "rust-boxed-slice"
            body = boxed_slice(stock, family, control.with_suffix(".rs"))
            programs[variant] = physical_program(stock, variant, kind, stock_symbol, body, observer)
        for arm, build in builds.items():
            name = kind
            body = build.object(build.export(name, source, proc), name, flags=["-DVIVE_OBSERVE=0", *TARGET])
            symbol = "vive_" + name
            programs[arm] = physical_program(build, arm, kind, symbol, body, observers[arm])
            probe = refusal_program(build, kind, symbol, body, observers[arm])
            for row in refusals(build, probe, source, proc, kind, modes[-1], model):
                denied.append(dict(kind=kind, arm=arm, **row))
            if earlier is not None:
                name, variant = "original_" + kind, "released-" + arm
                body = build.object(build.export(name, earlier, proc), name, flags=["-DVIVE_OBSERVE=0", *TARGET])
                programs[variant] = physical_program(build, variant, kind, "vive_" + name, body, observers[arm])
                probe = refusal_program(build, name, "vive_" + name, body, observers[arm])
                for row in refusals(build, probe, earlier, proc, kind, modes[-1], model):
                    denied.append(dict(kind=kind, arm=variant, **row))
            if family == "deque-rotate":
                name = "composed_" + kind
                body = build.object(build.export(name, composed_rotate(directory, source), proc), name,
                                    flags=["-DVIVE_OBSERVE=0", *TARGET])
                variant = "composed-" + arm
                programs[variant] = physical_program(build, variant, kind, "vive_" + name, body, observers[arm])
            if family == "deque-swap":
                name, variant = "occupied_" + kind, "occupied-" + arm
                candidate = occupied_swap(directory)
                body, outcome = selected_occupied(build, kind, candidate)
                admission.append(dict(kind=kind, arm=arm, provider="78399705e", **outcome))
                if body is not None:
                    programs[variant] = physical_program(build, variant, kind, "vive_" + name, body, observers[arm])
                    probe = refusal_program(build, name, "vive_" + name, body, observers[arm])
                    for row in refusals(build, probe, candidate, proc, kind, modes[-1], model):
                        denied.append(dict(kind=kind, arm=variant, **row))
        if family == "deque-swap":
            variant = "archived-occupied"
            body = archived_occupied(stock, kind)
            symbol = "vive_" + kind
            programs[variant] = physical_program(stock, variant, kind, symbol, body, observer)
            probe = refusal_program(stock, "historical_" + kind, symbol, body, observer)
            references = json.loads((HERE / "occupied-exports/reference.json").read_text())
            recorded = {(r["kind"], r["records"], r["mode"], r["denied"]): r["reference"] for r in references}
            for row in refusals(stock, probe, candidate, proc, kind, modes[-1], model, recorded):
                denied.append(dict(kind=kind, arm=variant, **row))
        if family == "priority-algorithms":
            for variant in ("previous", "current"):
                arm = "archived-" + variant
                programs[arm] = physical_program(stock, arm, kind, "vive_" + kind,
                                                 historical_search(stock, kind, variant), observer)
        if family == "compact-finish":
            for previous in (False, True):
                arm, body = compact_control(stock, kind, previous)
                programs[arm] = physical_program(stock, arm, kind, "vive_" + kind, body, observer)
        for (selected, n, mode), archived in cases.items():
            if selected != kind:
                continue
            expected, owners = model(kind, n, mode)
            for arm, old in archived.items():
                old_rows.append(dict(kind=kind, records=n, mode=mode, arm=arm, **historical_counts(old)))
                if "digest" in old and int(old["digest"]) != expected:
                    raise ValueError(f"independent model disagrees with archived {kind}({n}, {mode})")
                for field in ("expected_payloads", "original_payloads"):
                    if field in old and int(old[field]) != owners:
                        raise ValueError(f"independent owner count disagrees with {kind}({n}, {mode})")
            for arm, program in programs.items():
                counts = heap_counts(stock.run([program, n, mode, 1]), expected, owners)
                historical_arm = {"archived-previous": "previous",
                                  "archived-current": "vive", "archived-checked": "vive"}.get(arm)
                if arm.startswith(("occupied-", "released-")) or arm == "archived-occupied":
                    historical_arm = "vive"
                if historical_arm:
                    old = historical_counts(archived[historical_arm])
                    if any(counts[key] != value for key, value in old.items()):
                        raise ValueError(f"{kind}({n}, {mode}) {arm}: archived {old}, live {counts}")
                measured.append(dict(kind=kind, records=n, mode=mode, arm=arm, **counts))
    return dict(family=family, historical_table=record["evidence"][0], issuers={k: str(v) for k, v in issuers.items()},
                cc=stock.run([args.cc, "--version"]).stdout.splitlines()[0],
                cxx=stock.run([args.cxx, "--version"]).stdout.splitlines()[0],
                rustc=stock.run([args.rustc, "--version"]).stdout.strip(), libc=platform.libc_ver(),
                allocator_rows=measured, checked_refusals=denied, historical_rows=old_rows, provider_admission=admission)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("family")
    cli.add_argument("--core", type=Path, default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")))
    cli.add_argument("--before-core", type=Path, default=os.getenv("VIVE_BENCH_BEFORE_CORE"),
                     help="include a second checked compiler and its matched runtime")
    cli.add_argument("--cc", default=os.getenv("CC", "clang"))
    cli.add_argument("--cxx", default=os.getenv("CXX", "clang++"))
    cli.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    cli.add_argument("--full", action="store_true", help="include the second, larger archived size")
    cli.add_argument("--out", type=Path, help="write JSON to this path")
    args = cli.parse_args()
    if platform.system() != "Linux" or platform.libc_ver()[0] != "glibc":
        cli.error("the original allocator observer requires Linux with glibc")
    with tempfile.TemporaryDirectory(prefix="vive-collection-allocation-") as directory:
        report = run(args, Path(directory))
    output = json.dumps(report, separators=(",", ":")) + "\n"
    if args.out:
        args.out.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
