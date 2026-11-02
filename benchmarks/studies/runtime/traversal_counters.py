"""Live allocation and instruction observers for collection traversals and clear policies."""
from functools import partial
import os
import platform
import re
import shutil
import sys

from common import HISTORY, ROOT, history
from collection_counters import binaries, heap_counts, heap_row

CLOCK = HISTORY / "owned-vector"


def flags():
    return ["-march=x86-64-v3"] if platform.machine() == "x86_64" else []


def heap_observer(b):
    return b.object(CLOCK / "alloc_audit.c", "heap-observer", flags=["-DOWNED_AUDIT_HEAP", *flags()])


def archived_set_inputs(b):
    source = ROOT / "benchmarks/cases/stdlib/hash/std_hash_common/set_iteration"
    controls = b.out / "set-iteration-controls"
    controls.mkdir(exist_ok=True)
    helpers = b.out / "owned-collections"
    if not helpers.exists():
        helpers.symlink_to(HISTORY / "owned-collections", target_is_directory=True)
    for name in ("controls.cpp", "controls.rs"):
        shutil.copyfile(source / name, controls / name)
    return source, controls


def set_digest(kind, n, mode):
    from importlib import import_module
    hash_words = import_module("bench.derived-keys.check").digest
    mask = (1 << 64) - 1
    total = 0
    for i in range(n):
        if mode >= 2 and i & 3:
            continue
        key = (i * 2654435761 + 109) & mask
        fields = (key,) if kind == "set_words" else (2, key, key ^ 90)
        total += hash_words(fields)
    return total & mask


FAMILIES = {
    "vector": ("vector-iteration", ("iter_words", "iter_owners"), range(5), "measure.py"),
    "deque": ("deque-iteration", ("ring_words", "ring_owners"), range(6), "measure.py"),
    "list": ("linked-list", ("list_iterate",), range(7), "iteration_study.py"),
    "reads": ("sequence-reads", ("deque_reads", "list_reads"), range(2), "measure.py"),
    "tree": ("btree-into", ("map_into", "set_into"), range(6), "check.py"),
    "map": ("map-iteration", ("iter_words", "iter_owners"), range(4), "measure.py"),
    "set": ("set-iteration", ("set_words", "set_owners"), range(4), None),
}


def tree_into_digest(oracle, kind, n, mode):
    if mode == 0:
        return 0
    pattern = (1 << 64) - 1 if mode == 2 else 0xAAAAAAAAAAAAAAAA if mode >= 3 else 0
    return oracle(kind.removesuffix("_into"), n, int(mode == 5), pattern, n // 4 if mode == 4 else n + 1, 0)[0]


def traversal_heap(b, names):
    sys.path.insert(0, str(HISTORY.parent))
    rows = []
    for name in names:
        folder, kinds, modes, script = FAMILIES[name]
        if script:
            source = controls = HISTORY / folder
            module = history(folder + "-oracle", folder + "/" + script)
            oracle = partial(tree_into_digest, module.oracle) if name == "tree" else module.digest
        else:
            source, controls = archived_set_inputs(b)
            oracle = set_digest
        binaries(b, source, kinds, audit=True, controls=str(controls / "controls"))
        # The random-read subject indexes with a power-of-two mask.
        sizes = (32, 4096) if name == "reads" else (33, 4096)
        for kind in kinds:
            for mode in modes:
                for n in sizes:
                    expected = oracle(kind, n, mode)
                    owners = n if kind.endswith("_owners") or kind in {"list_iterate", "deque_reads", "list_reads", "map_into"} else 0
                    for arm in ("vive", "cpp", "rust"):
                        counts = heap_row(b, kind, arm, n, mode, expected, owners)
                        rows.append(dict(family=folder, mode=mode, **counts))
    return rows


def guest_count(b, exe, tag, args, *, symbol=None, stdin=None):
    path = b.out / (tag + ".callgrind")
    markers = (["--collect-atstart=no", "--toggle-collect=" + symbol] if symbol else ["--instr-atstart=no"])
    result = b.run(["valgrind", "--tool=callgrind", "--quiet", *markers,
                    "--callgrind-out-file=" + str(path), exe, *args], input=stdin, env={**os.environ, "LD_BIND_NOW": "1"})
    ir = int(re.search(r"^totals:\s*(\d+)", path.read_text(), re.M)[1])
    if not ir:
        raise ValueError(f"{tag}: selected region did not execute")
    return result.stdout.strip(), ir


def vector_guest(b):
    src = HISTORY / "vector-iteration"
    sys.path.insert(0, str(HISTORY.parent))
    oracle = history("vector_iter_digest", "vector-iteration/measure.py").digest
    binaries(b, src, ("iter_words",), audit=False)
    rows = []
    for arm in ("vive", "cpp", "rust"):
        exe = b.out / ("iter_words-" + arm)
        symbol = ("vive_" if arm == "vive" else "run_") + "iter_words"
        for mode in (0, 1, 2):
            stdout, ir = guest_count(b, exe, arm + "-" + str(mode), [4096, mode, 1], symbol=symbol)
            digest = int(stdout.split()[0])
            if digest != oracle("iter_words", 4096, mode):
                raise ValueError("word iterator produced the wrong digest")
            rows.append(dict(implementation=arm, records=4096, mode=mode, digest=digest,
                             guest_instructions=ir, worker=symbol))
    return rows


# These calls sample the allocator at the existing tree-length observations.
# Storing the snapshots avoids I/O while the allocator interposer is active.
TREE_HOST = r"""
#include "alloc_audit.h"
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool KERNEL(uint64_t, uint64_t, uint64_t *);
static struct allocation_heap rounds[6];
static size_t observed;
bool vive_observe_heap(uint64_t round) {
    if (round >= 6 || round != observed) abort();
    rounds[observed++] = allocation_audit_heap();
    return true;
}
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    uint64_t n = strtoull(argv[1], NULL, 10), mode = strtoull(argv[2], NULL, 10), digest = 0;
    allocation_audit_begin();
    bool ok = KERNEL(n, mode, &digest);
    struct allocation_heap end = allocation_audit_heap();
    allocation_audit_end();
    if (!ok) return 1;
    printf("%" PRIu64 "\n", digest);
    for (size_t i = 0; i < observed; ++i)
        printf("%zu %zu %zu\n", rounds[i].live_blocks, rounds[i].live_requested_bytes, rounds[i].live_usable_bytes);
    printf("%zu %zu %zu\n", end.live_blocks, end.live_requested_bytes, end.live_usable_bytes);
    return 0;
}
"""


def tree_clear_heap(b):
    src = HISTORY / "btree-into"
    source = src / "clear_clock.vive"
    input_file = b.out / "clear-snapshots.vive"
    library = os.path.relpath(HISTORY / "btree-bounds/bounds.vive", b.out)
    text = source.read_text().replace("import ../btree-bounds/bounds.vive", f"import {library}\n"
        "private foreign trusted nounwind proc observe_heap c vive_observe_heap in r:word ok = err =")
    text = text.replace("  mul h h 33\n  add h h size", "  call observe_heap r -> measured measured\n"
                        "measured:\n  mul h h 33\n  add h h size")
    input_file.write_text(text)
    rust_source = b.out / "clear-snapshots.rs"
    rust_source.write_text('extern "C" { fn vive_observe_heap(round: u64) -> bool; }\n' +
        (src / "clear_clock.rs").read_text().replace("    for r in 0..=rounds {",
            "    for r in 0..=rounds {\n        unsafe { vive_observe_heap(r); }"))
    host = b.out / "snapshot-host.c"
    host.write_text(TREE_HOST)
    native_flags = flags()
    stock = b.rust_library(rust_source, "clear-rust", flags=["-Ctarget-cpu=x86-64-v3"] if native_flags else [])
    observer = heap_observer(b)
    keys = history("clear_keys", "btree-into/check.py").keys
    rows = []
    for kind in ("map_clear", "set_clear"):
        unit = b.export(kind, input_file, kind + "_run", [input_file])
        vive = b.object(unit, kind + "-body", flags=native_flags)
        for arm, body in [("vive", vive), ("rust", stock)]:
            symbol = ("vive_" if arm == "vive" else "run_") + kind
            name = kind + "-" + arm
            driver = b.object(host, name + "-driver", flags=["-I", CLOCK, "-DKERNEL=" + symbol, *native_flags])
            exe = b.link(name, [driver, observer, body])
            for n in (33, 4096):
                for policy, offset in [("clear", 0), ("fresh", 8), ("reuse", 16)]:
                    if arm == "rust" and policy == "reuse":
                        # The retained Rust subject has ordinary clear and replacement.
                        continue
                    for mode in range(6):
                        total_rounds = (0, 1, 1, 4, 2, 4)[mode]
                        refill = 0 if mode == 1 else n // 16 if mode == 5 else n
                        expected = 7 * 33 + len(keys(n, int(mode == 4)))
                        for _ in range(total_rounds):
                            expected = (expected * 33 + refill) & ((1 << 64) - 1)
                        result = b.run([exe, n, mode + offset])
                        snapshots = result.stdout.splitlines()[1:]
                        counts = heap_counts(result, expected, n if kind == "map_clear" else 0)
                        stages = [dict(zip(("live_blocks", "requested_bytes", "usable_bytes"),
                                           map(int, item.split()), strict=True)) for item in snapshots]
                        if len(stages) != total_rounds + 2 or any(stages[-1].values()):
                            raise ValueError("clear/refill lost a length checkpoint or retained heap after disposal")
                        rows.append(dict(collection=kind, implementation=arm, records=n, mode=mode,
                                         policy=policy, rounds=stages[:-1], after_disposal=stages[-1], **counts))
    return rows


def fixed_reverse_guest(b):
    src = HISTORY / "vector-iteration"
    stored = src / "results/back-only/sources"
    prefix = os.path.relpath(HISTORY, b.out) + "/"
    variants = {}
    for arm in ("public", "raw", "direct"):
        subject = b.out / (arm + ".vive")
        subject.write_text((stored / subject.name).read_text().replace("../core/bench/", prefix))
        variants[arm] = subject
    for suffix in ("cpp", "rs"):
        control = b.out / ("fixed." + suffix)
        control.write_text((stored / control.name).read_text().replace("../core/bench/", prefix))
    binaries(b, src, ("iter_words",), audit=False, controls=str(b.out / "fixed"),
             export_prefix="dynamic_", variants={"iter_words": variants})
    sys.path.insert(0, str(HISTORY.parent))
    oracle = history("fixed_reverse_digest", "vector-iteration/measure.py").digest
    expected = oracle("iter_words", 4096, 1)
    rows = []
    for arm in ("vive", *variants, "cpp", "rust"):
        body = ("dynamic" if arm == "vive" else arm) + "_iter_words"
        symbol = "run_iter_words" if arm in {"rust", "cpp"} else "vive_" + body
        output, ir = guest_count(b, b.out / ("iter_words-" + arm), arm, [4096, 1, 1], symbol=symbol)
        digest = int(output.split()[0])
        if digest != expected:
            raise ValueError(f"{arm} reverse iterator returned {digest}, expected {expected}")
        row = dict(implementation=arm, records=4096, digest=digest, guest_instructions=ir, worker=symbol)
        if arm in variants:
            row["text_bytes"] = b.sizes(b.out / (body + ".o"))["text_bytes"]
        rows.append(row)
    return rows


def linked_clear_guest(b):
    src = HISTORY / "linked-list"
    subject = src / "clear_cost.vive"
    unit = b.export("clear_region", subject, "clear_region", [subject])
    body = b.object(unit, "clear-body", flags=flags())
    meter = b.object(HISTORY / "utf8-owned-bytes/meter.c", "clear-meter", flags=flags())
    b.run(["ar", "rcs", b.out / "libclear.a", body, meter])
    exe = b.out / "clear-regions"
    target = ["-Ctarget-cpu=x86-64-v3"] if flags() else []
    b.run([b.rust, "--edition=2021", "-Copt-level=3", *target, src / "clear_cost.rs",
           "-L", b.out, "-l", "static=clear", "-o", exe])
    rows = []
    for n, mode, holes in [(0, 0, 0), (9, 1, 1), (255, 0, 0), (1023, 1, 1)]:
        expected = b.run([exe, "rust", n, mode, holes]).stdout.strip()
        for arm in ("vive", "rust"):
            digest, ir = guest_count(b, exe, f"clear-{n}-{arm}", [arm, n, mode, holes])
            if digest != expected:
                raise ValueError(f"clear lost an owner for {n=} {mode=} {holes=}")
            rows.append(dict(implementation=arm, records=n, mode=mode, holes=holes,
                             digest=int(digest), guest_instructions=ir))
    return rows


def heap_iterator_guest(b):
    src = HISTORY / "heap-storage"
    unit = b.export("heap_iter", src / "probe.vive", "heap_iter_trace")
    native = b.object(unit, "heap-body", flags=flags())
    rust_flags = ["-Ctarget-cpu=x86-64-v3"] if flags() else []
    stock = b.rust_library(src / "iterator.rs", "heap-rust", flags=rust_flags)
    oracle = b.out / "heap-oracle"
    b.run([b.rust, "--edition=2021", "-O", src / "iterator.rs", "-o", oracle])
    exes = {}
    for arm, body in [("vive", native), ("rust", stock)]:
        options = ["-DHEAP_STOCK"] if arm == "rust" else []
        driver = b.object(src / "iterator_cost.c", arm + "-driver", flags=[*options, *flags()])
        exes[arm] = b.link("heap-" + arm, [driver, body])
    mixed = 0xE4E4E4E4E4E4E4E4
    schedules = [("small", 9, mixed, 4, 11), ("forward", 63, 0, 3, 60),
                 ("back", 127, (1 << 64) - 1, 7, 126), ("mixed", 127, mixed, 3, 183),
                 ("post-exhaustion", 127, mixed, 180, 250)]
    rows = []
    for shape, n, plan, fork, rank in schedules:
        args = [n, plan, fork, rank]
        expected = b.run([oracle], input=" ".join(map(str, args)) + "\n").stdout.strip()
        for arm, exe in exes.items():
            result, ir = guest_count(b, exe, shape + "-" + arm, args)
            if result != expected:
                raise ValueError(f"{shape} heap traversal returned {result}, expected {expected}")
            rows.append(dict(implementation=arm, shape=shape, records=n, plan=plan, fork=fork,
                             rank=rank, digest=int(result), guest_instructions=ir))
    return rows


DEQUE_REGIONS = {
    "deque-drain": ("drained", "drain", "drain_range", "xatu_drain",
                    {"near-front", "near-back", "partial-alternating"}),
    "deque-filter": ("retained", "retained", "filter_trace", "xatu_filter",
                     {"keep-all", "early-close", "mutate", "replace"}),
}


def deque_region_guest(b, family):
    src = HISTORY / family
    client = history(family + "-client", family + "/client.py")
    root, export, procedure, region, labels = DEQUE_REGIONS[family]
    resolver = b.core / "bench/slice-match/query-only/Worker.lean"
    env = {**os.environ, "LEAN_PATH": str(b.core / ".lake/build/lib/lean")}
    counter = history("deque_scoped_ir", "owned-vector/scoped_ir.py")
    driver = b.out / "deque-host.c"
    driver.write_text(client.DRIVER)
    main = b.object(driver, "driver", flags=flags())
    rows = []
    for kind in ("word", "owner"):
        directory = b.out / kind
        directory.mkdir(exist_ok=True)
        subject = client.make(directory, kind)
        unit = b.export(export, subject, root)
        entry = b.entry(export, subject)
        worker = b.run([b.args.lean, "--run", resolver, entry, root, procedure], env=env).stdout.strip()
        code = unit.read_text()
        signature = "static inline bool " + worker + "("
        if code.count(signature) != 2:
            raise ValueError(f"{procedure} did not resolve to a unique generated worker")
        code = code.replace(signature, "__attribute__((noinline)) bool " + region + "(")
        unit.write_text(code.replace(worker + "(", region + "("))
        cpp_flags = ["-DOWNED"] if kind == "owner" else []
        rust_flags = (["-Ctarget-cpu=x86-64-v3"] if flags() else []) + (["--cfg", "owned"] if kind == "owner" else [])
        bodies = {"vive": b.object(unit, kind + "-body", flags=flags()),
                  "cpp": b.object(src / "cost.cpp", kind + "-cpp", cpp=True, flags=[*flags(), *cpp_flags]),
                  "rust": b.rust_library(src / "cost.rs", kind + "-rust", flags=rust_flags)}
        for arm, body in bodies.items():
            exe = b.link(kind + "-" + arm, [main, body], cpp=arm == "cpp")
            for label, args in client.cases(256):
                if label not in labels:
                    continue
                expected = client.expected(args)
                stem = f"{kind}-{arm}-{label}"
                output, whole = guest_count(b, exe, stem + "-whole", args, symbol="vive_" + export)
                scoped, ir = guest_count(b, exe, stem + "-region", args, symbol=region)
                _, _, edges = counter.read(b.out / (stem + "-whole.callgrind"), [region])
                if int(output) != expected or scoped != output or edges[region] != ir:
                    raise ValueError(f"{stem} differs in digest or included region")
                rows.append(dict(element=kind, implementation=arm, shape=label, records=256,
                                 digest=expected, guest_instructions_whole=whole, guest_instructions_region=ir))
    return rows


def resident_slice(b, family):
    """Use the original resident fixture and its query bridge to exclude setup."""
    workload = HISTORY / family / "traversal"
    common = HISTORY / "slice-chunks/traversal"
    support = HISTORY / "slice-match/query-only"
    model = history(family + "-oracle", family + "/traversal/measure.py")
    env = {**os.environ, "LEAN_PATH": str(b.core / ".lake/build/lib/lean")}
    resolver = b.core / "bench/slice-match/query-only/Worker.lean"
    bridge = b.object(support / "bridge.c", "bridge", flags=flags())
    options = ["-DPREPARE=prepare_query", "-DKERNEL=run_query", *flags()]
    main = b.object(CLOCK / "driver.c", "driver", flags=options)
    audit_driver = b.object(CLOCK / "driver.c", "audit-driver", flags=[*options, "-DOWNED_ALLOC_AUDIT=1"])
    audit = heap_observer(b)
    rows = []
    for kind in model.KINDS:
        owner = kind.endswith("_owner")
        directory = b.out / kind
        directory.mkdir(exist_ok=True)
        source = workload / "workload.vive"
        unit = b.export(kind, source, kind)
        shutil.copyfile(unit, directory / "unit.c")
        symbol = b.run([b.args.lean, "--run", resolver, b.entry(kind, source), kind, "traverse"],
                       env=env).stdout.strip()
        body = b.object(common / "fixture.c", kind + "-body",
                        flags=[*flags(), "-I", directory, "-DOWNER=" + str(int(owner)),
                               "-DTRAVERSE=" + symbol, "-DVIVE_OBSERVE=0"])
        rust_flags = (["-Ctarget-cpu=x86-64-v3"] if flags() else []) + (["--cfg", "owner"] if owner else [])
        stock = b.rust_library(workload / "stock.rs", kind + "-rust", flags=rust_flags)
        bodies = {"vive": body, "rust": stock}
        if family == "slice-iter":
            bodies["cpp"] = b.object(workload / "owner-order/stock.cpp", kind + "-cpp", cpp=True,
                                      flags=[*flags(), "-DOWNER=" + str(int(owner))])
        for arm, obj in bodies.items():
            name = kind + "-" + arm
            checked = b.link(name + "-audit", [audit_driver, bridge, audit, obj], cpp=arm == "cpp")
            modes = (1, 2, 3) if arm == "cpp" else model.MODES
            for mode in modes:
                digest = (3 * model.expected(4096, mode)) & ((1 << 64) - 1)
                counts = heap_counts(b.run([checked, 4096, mode, 3]), digest)
                if counts["allocations"] or counts["live_reallocs"]:
                    raise ValueError(f"{name}/{mode} allocated inside the resident traversal")
                rows.append(dict(observation="query-heap", implementation=arm, collection=kind,
                                 records=4096, mode=mode, traversals=3, **counts))
            if family == "slice-iter" and owner:
                exe = b.link(name + "-profile", [main, bridge, obj], cpp=arm == "cpp")
                for mode in (1, 2, 3):
                    trace = b.out / f"{name}-{mode}.callgrind"
                    command = ["valgrind", "--tool=callgrind", "--quiet", "--cache-sim=yes", "--branch-sim=yes",
                               "--collect-atstart=no", "--toggle-collect=state_query", "--callgrind-out-file=" + str(trace),
                               exe, 4096, mode, 3]
                    result = b.run(command, env={**os.environ, "LD_BIND_NOW": "1"})
                    digest = int(result.stdout.split()[0])
                    lines = trace.read_text().splitlines()
                    events = next(line.split()[1:] for line in lines if line.startswith("events: "))
                    values = next(line.split()[1:] for line in lines if line.startswith("totals: "))
                    totals = dict(zip(events, map(int, values)))
                    if digest != ((3 * model.expected(4096, mode)) & ((1 << 64) - 1)) or not totals["Ir"]:
                        raise ValueError(f"{name}/{mode} lost the query result or scope")
                    rows.append(dict(observation="resident-owner-order", implementation=arm, collection=kind,
                                     records=4096, mode=mode, traversals=3, digest=digest,
                                     guest_instructions=totals["Ir"], conditional_branches=totals["Bc"],
                                     conditional_mispredictions=totals.get("Bcm", 0), simulated_d1_read_misses=totals.get("D1mr", 0)))
    return rows


STUDIES = {
    "hash-traversal-heap": partial(traversal_heap, names=("map", "set")),
    "sequence-traversal-heap": partial(traversal_heap, names=("vector", "deque", "list", "reads")),
    "btree-clear-heap": tree_clear_heap,
    "btree-consuming-heap": partial(traversal_heap, names=("tree",)),
    "vector-traversal-instructions": vector_guest,
    "vector-reverse-instructions": fixed_reverse_guest,
    "list-clear-instructions": linked_clear_guest,
    "heap-traversal-instructions": heap_iterator_guest,
    "deque-drain-instructions": partial(deque_region_guest, family="deque-drain"),
    "deque-filter-instructions": partial(deque_region_guest, family="deque-filter"),
    "slice-iterator-counters": partial(resident_slice, family="slice-iter"),
    "slice-chunk-counters": partial(resident_slice, family="slice-chunks"),
}
