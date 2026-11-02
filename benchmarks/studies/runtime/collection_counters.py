"""Observe original container entries, their physical heap and their guest instructions."""
import csv
from pathlib import Path
import platform
import shutil
import sys

from common import HISTORY, history


def binaries(b, source, kinds, *, audit, controls="controls", export_prefix="", variants=None):
    """Build the owning-container harness with the selected compiler's actual C exports."""
    shared = HISTORY / "owned-vector"
    # Valgrind 3.22 on the original x86 cohort supports the v3 instruction set.
    cflags = ["-march=x86-64-v3"] if platform.machine() == "x86_64" else []
    rflags = ["-Ctarget-cpu=x86-64-v3"] if cflags else []
    cpp = b.object(source / (controls + ".cpp"), "cpp", cpp=True, flags=cflags)
    rust = b.rust_library(source / (controls + ".rs"), "rust", flags=rflags)
    observer = ([b.object(shared / "alloc_audit.c", "heap-audit", flags=["-DOWNED_AUDIT_HEAP", *cflags])]
                if audit else [])
    for kind in kinds:
        bodies = {"cpp": ("run_" + kind, cpp), "rust": ("run_" + kind, rust)}
        programs = {"vive": source / (kind + ".vive")}
        if variants:
            programs.update(variants[kind])
        for arm, path in programs.items():
            name = export_prefix + kind if arm == "vive" else arm + "_" + kind
            body = b.object(b.export(name, path, kind + "_run"), name, flags=["-DVIVE_OBSERVE=0", *cflags])
            bodies[arm] = ("vive_" + name, body)
        for arm, (symbol, body) in bodies.items():
            name = f"{kind}-{arm}"
            driver = b.object(shared / "driver.c", name + "-driver",
                              flags=["-DKERNEL=" + symbol, f"-DOWNED_ALLOC_AUDIT={int(audit)}", *cflags])
            b.link(name, [driver, *observer, body], cpp=arm == "cpp")


def heap_counts(result, expected_digest, expected_payloads=0):
    # Some original clients print resident checkpoints before the final audit.
    audit = result.stderr.splitlines()[-1]
    malloc, calloc, initial, frees, resizes, sized, total, peak, live, usable = map(int, audit.split())
    allocations = malloc + calloc + initial
    if int(result.stdout.split()[0]) != expected_digest or allocations != frees or sized < expected_payloads or live or usable:
        raise ValueError(f"wrong digest, release or payload count: {result.args}")
    return dict(digest=expected_digest, expected_payloads=expected_payloads, allocations_16_bytes=sized,
                allocations=allocations, frees=frees, malloc=malloc, calloc=calloc,
                initial_reallocs=initial, live_reallocs=resizes, total_requested_bytes=total,
                peak_requested_bytes=peak, final_live_requested_bytes=live, final_live_usable_bytes=usable)


def heap_row(b, kind, arm, n, mode, digest, expected_payloads):
    result = b.run([b.out / f"{kind}-{arm}", n, mode, 1])
    return dict(collection=kind, implementation=arm, records=n,
                **heap_counts(result, digest, expected_payloads))


def owned_heap(b):
    oracle = history("owned_lifecycle_oracle", "owned-collections/oracle.py")
    binaries(b, HISTORY / "owned-collections", ("deque", "map"),
             audit=True, controls="collections", export_prefix="owned_")
    rows = []
    for kind, reserved in (("deque", False), ("map", False), ("map", True)):
        for n in (33, 4096):
            for arm in ("cpp", "rust", "vive"):
                row = heap_row(b, kind, arm, n, int(reserved), oracle.digest(kind, n), oracle.expected_payloads(kind, n))
                rows.append(dict(reserved=reserved, **row))
    return rows


def owned_profile(b):
    binaries(b, HISTORY / "owned-collections", ("deque", "map", "set"),
             audit=False, controls="collections", export_prefix="owned_")
    report = b.out / "owned-profile.tsv"
    b.run([sys.executable, HISTORY / "owned-collections/profile.py", "--bin-dir", b.out, "--out", report,
           "--profiles", b.out / "profiles"])
    with report.open() as source:
        return [{key: value if key in {"case", "app"} else int(value) for key, value in row.items()}
                for row in csv.DictReader(source, delimiter="\t")]


def variant_directory(b, source, name):
    client = b.out / (name + "-source") / "bench" / source.name
    client.mkdir(parents=True, exist_ok=True)
    std = client.parents[1] / "std"
    std.unlink(missing_ok=True)
    std.symlink_to(HISTORY.parent / "std", target_is_directory=True)
    return client


def variant_roots(source, client, kinds, name):
    variants = {}
    for kind in kinds:
        path = client / (kind + ".vive")
        shutil.copyfile(source / path.name, path)
        variants[kind] = {name: path}
    return variants


def mode_heaps(b, kinds, sizes, arms, digest, payloads):
    rows = []
    for kind in kinds:
        for mode in range(4):
            for n in sizes:
                expected, owners = digest(kind, n, mode), payloads(kind, n)
                for arm in arms:
                    rows.append(dict(mode=mode, **heap_row(b, kind, arm, n, mode, expected, owners)))
    return rows


def map_entry_heap(b):
    """Profile the cached entry ticket and the original composed lookup on the same tape."""
    source = HISTORY / "map-entry"
    model = history("original_map_entry_model", "map-entry/measure.py")
    client = variant_directory(b, source, "composed")
    ordered = client.parent / "ordered"
    ordered.unlink(missing_ok=True)
    ordered.symlink_to(HISTORY / "ordered", target_is_directory=True)
    shutil.copyfile(source / "composed.vive", client / "composed.vive")
    text = (source / "entry.vive").read_text().replace("import cached.vive", "import composed.vive")
    (client / "entry.vive").write_text(text)
    kinds = ("entry_hits", "entry_misses")
    binaries(b, source, kinds, audit=True, variants=variant_roots(source, client, kinds, "composed"))
    return mode_heaps(b, kinds, (128, 4096), ("cpp", "rust", "vive", "composed"), model.digest, model.payloads)


def fifo_heap(b):
    """Compare actual storage requests for two-buffer FIFO and ring representations."""
    source = HISTORY / "compare-fifo"
    model = history("original_fifo_model", "compare-fifo/measure.py")
    client = variant_directory(b, source, "ring")
    shutil.copyfile(source / "pattern.vive", client / "pattern.vive")
    shutil.copyfile(source / "deque-api.vive", client / "api.vive")
    kinds = ("fifo_words", "fifo_owners")
    binaries(b, source, kinds, audit=True, variants=variant_roots(source, client, kinds, "ring"))
    return mode_heaps(b, kinds, (4096,), ("cpp", "rust", "vive", "ring"), model.digest,
                      lambda kind, n: n if kind == "fifo_owners" else 0)


def deque_growth_heap(b):
    """Observe a full ring grown at each of its original head offsets."""
    source = HISTORY / "deque-gap"
    model = history("original_wrapped_growth_model", "deque-gap/measure.py")
    kinds = ("wrap_words", "wrap_owners")
    binaries(b, source, kinds, audit=True)
    return mode_heaps(b, kinds, (4096,), ("cpp", "rust", "vive"), model.digest,
                      lambda kind, n: model.payload_count(kind, n) or 0)


def hash_lifecycle_heap(b, family):
    """Measure the registered word/owner hash clients with their original finite oracle."""
    from common import ROOT
    from tempfile import mkdtemp

    sys.path.insert(0, str(ROOT))
    from benchmarks.build import freeze_kernel
    from benchmarks.catalog import load_catalog

    source = HISTORY / family
    sys.path.insert(0, str(source))
    model = history("hash_resource_model", f"{family}/measure.py")
    kernels, _ = load_catalog()
    modes = model.MODES
    cflags = ["-march=x86-64-v3"] if platform.machine() == "x86_64" else []
    rustflags = ["-Ctarget-cpu=x86-64-v3"] if cflags else []
    shared = HISTORY / "owned-vector"
    audit = b.object(shared / "alloc_audit.c", "heap-audit", flags=["-DOWNED_AUDIT_HEAP", *cflags])
    rows = []
    for kind, owning in model.KINDS.items():
        key = "std_" + family.replace("-", "_") + "_" + kind
        spec = kernels[key]
        scratch = Path(mkdtemp(dir=b.out, prefix=kind + "-"))
        fixture = scratch / "inputs"
        entry = freeze_kernel(spec, fixture, scratch / "source")
        unit = b.export(kind, entry, spec.procedure)
        bodies = {
            "vive": ("vive_" + kind, b.object(unit, kind + "-vive", flags=["-DVIVE_OBSERVE=0", *cflags])),
            "cpp": (spec.symbols["cpp"], b.object(fixture / "baseline.cpp", kind + "-cpp", cpp=True, flags=cflags)),
            "rust": (spec.symbols["rust"], b.rust_library(fixture / "baseline.rs", kind + "-rust",
                     flags=[*rustflags, *(flag for cfg in spec.rust_cfg for flag in ("--cfg", cfg))])),
        }
        for arm, (symbol, body) in bodies.items():
            name = f"{kind}-{arm}"
            driver = b.object(shared / "driver.c", name + "-driver",
                              flags=["-DKERNEL=" + symbol, "-DOWNED_ALLOC_AUDIT=1", *cflags])
            b.link(name, [driver, audit, body], cpp=arm == "cpp")
        for mode in modes:
            n = 256
            if family == "hash-storage":
                digest, payloads = model.model(n, mode)
            elif family == "hash-drain":
                digest, payloads = model.expected(kind, n, mode)
            else:
                digest, payloads = model.model(kind, n, mode)
            for arm in bodies:
                rows.append(dict(mode=mode, **heap_row(b, kind, arm, n, mode, digest, payloads if owning else 0)))
    return rows
