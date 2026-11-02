"""Replay original allocation refusals and observe the addresses of returned residents."""
from pathlib import Path
import gzip
import json
import re
import struct
import tempfile
import subprocess

from .build import ARCH
from .sources import ROOT, SOURCES


def captured(path):
    return json.loads(gzip.open(path, "rt").read())


def emit(native, checked, procedure, symbol, *, granted=False):
    entry = native.entry(procedure, checked)
    args = [native.bins / "nativeC", "export", entry, procedure, symbol]
    if granted: args.extend(["--trust-foreign-module", checked])
    return native.run(args).stdout


def compile_probe(native, directory, driver, *, flags=()):
    binary = directory / "probe"
    native.run([native.cc, "-O3", "-std=c11", *ARCH, *flags, "-I", directory, "-I", native.runtime,
                "-I", ROOT / "core/bench/owned-vector", driver, "-o", binary])
    return binary


def observe(binary, tape):
    # The full owning-tree tape exceeds Darwin pipe capacity in both directions.
    with tempfile.TemporaryFile() as source, tempfile.TemporaryFile() as result:
        source.write(tape)
        source.seek(0)
        p = subprocess.run([binary], stdin=source, stdout=result, stderr=subprocess.PIPE)
        if p.returncode: raise RuntimeError(f"{binary} refused the replay: {p.stderr.decode()[-750:]}")
        result.seek(0)
        return result.read().decode().splitlines()


def compare(actual, original, name):
    if len(actual) != len(original):
        raise RuntimeError(f"{name} returned {len(actual)} of {len(original)} histories")
    for index, (a, b) in enumerate(zip(actual, original)):
        if a != b:
            raise RuntimeError(f"{name} history {index}\nobserved {str(a)[:380]}\noriginal {str(b)[:380]}")


def first_owners(build, kind, folder):
    original = captured(SOURCES / "defaults" / ("first-" + kind + ".json.gz"))
    cases = original["rows"]
    tape = "".join(" ".join(map(str, r["input"])) + "\n" for r in cases).encode()
    results = []
    for label, native in build.natives.items():
        lane = folder / (label + "-" + kind)
        lane.mkdir(parents=True, exist_ok=True)
        checked = build.tree(label, "eight") / "hash-storage" / ("first_" + kind + "_owners.vive")
        unit = emit(native, checked, "first_owned_" + kind, "vive_first_owned_hash")
        (lane / "unit.c").write_text(unit)
        exe = compile_probe(native, lane, SOURCES / "defaults/first_hash_owners.c",
                            flags=["-I", build.tree(label, "eight") / "owned-vector"])
        compare(observe(exe, tape), [r["out"] for r in cases], label + "-" + kind)
        q = original["qualification"]
        results.append(dict(issuer=label, frames=len(cases), first_backing_refusals=q["first_backing_refusals"],
                            retries_with_original_owners=q["retried_with_original_owners"]))
    return results


def identity_probe(unit):
    # The original generated-C observer reads the actual bucket before removal, then
    # compares the returned value and any returned key to the two recorded addresses.
    # The unified optimizer folds the known 7 * 33 at the marked miss continuation.
    point = unit.index("static inline int vv_p_0(")
    unit = unit[:point] + (SOURCES / "removal/capture_removal_resident.c").read_text() + "\n" + unit[point:]
    replacements = {
        "L1: s15 = UINT64_C(7);": "L1: capture_resident(&s7.f0, a1, a2, a3); s15 = UINT64_C(7);",
        "L20: s11 = &s8;": "L20: assert(expected_hit && (uintptr_t)s8.f0.data==saved_key); s11 = &s8;",
        "L28: if (!(UINT64_C(0) < s12.len))": "L28: observed_hit(&s12,a5,a3); if (!(UINT64_C(0) < s12.len))",
    }
    for old, new in replacements.items():
        if unit.count(old) != 1: raise RuntimeError(f"Original address observer has no unique {old} site")
        unit = unit.replace(old, new)
    unit, count = re.subn(r"^L33: (?=s15 = )", "L33: observed_miss(a5,a3); ", unit, flags=re.M)
    if count != 1: raise RuntimeError("Original miss observation no longer has a unique continuation")
    return unit


def removal_owners(build, folder):
    original = captured(SOURCES / "removal/custody.json.gz")
    def octets(s): return b"" if s == "-" else bytes.fromhex(s)
    def encode(row, deny):
        a, b = octets(row["keys"]), octets(row["query"])
        return struct.pack("=5Qq", len(a), len(b), int(row["start"]), int(row["width"]), int(row["reserve"]), deny) + a + b
    rows = original["cases"]
    normal = b"".join(encode(row, -1) for row in rows)
    results = []
    for label, native in build.natives.items():
        bench = build.tree(label, "removal")
        source = bench / "packed-lookup/removal.vive"
        for procedure, recorded in original["outputs"].items():
            lane = folder / label / procedure
            lane.mkdir(parents=True, exist_ok=True)
            unit = emit(native, source, procedure, "vive_probe")
            (lane / "unit.c").write_text(unit)
            driver = bench / "packed-lookup/audit.c"
            exe = compile_probe(native, lane, driver)
            attempts = [int(line.split()[2]) for line in recorded[:len(rows)]]
            schedules = [(index, denied) for index in range(0, len(rows), 13)
                         for denied in range(attempts[index] + 1)]
            tape = normal + b"".join(encode(rows[i], deny) for i, deny in schedules)
            compare(observe(exe, tape), recorded, label + "-" + procedure)
            (lane / "unit.c").write_text(identity_probe(unit))
            physical = compile_probe(native, lane, driver)
            compare(observe(physical, normal), recorded[:len(rows)], label + "-" + procedure + "-addresses")
            results.append(dict(issuer=label, procedure=procedure, ordinary=len(rows), original_addresses=len(rows),
                                physical_refusals=sum(deny < attempts[i] for i, deny in schedules),
                                allowed_after_allocation_schedule=sum(deny == attempts[i] for i, deny in schedules)))
        refused = bench / "packed-lookup/removal_live_key.vive"
        entry = native.entry("rejected_removal", refused)
        cmd = [native.bins / "nativeC", "export", entry, "borrowed_resident_removal", "vive_forbidden_removal"]
        probe = subprocess.run(cmd, capture_output=True, text=True)
        if probe.returncode == 0: raise RuntimeError("Mutation was accepted with a live key from the same map")
        diagnostic = (probe.stderr or probe.stdout).strip().splitlines()[-1]
        if not any(word in diagnostic.lower() for word in ("borrow", "loan", "view", "live", "access")):
            raise RuntimeError("Unexpected rejection: " + diagnostic)
        results.append(dict(issuer=label, procedure="borrowed_resident_removal", refused=True, diagnostic=diagnostic))
    return results


def packed_owners(build, folder):
    rows = [json.loads(line) for line in gzip.open(SOURCES / "packed/owner-histories.jsonl.gz", "rt")]
    tape = "".join(" ".join(map(str, [*inputs, denied])) + "\n" for inputs, denied, _ in rows).encode()
    original = [truth for _, _, truth in rows]
    metrics = json.loads((SOURCES / "packed/owner-qualification.json").read_text())
    results = []
    for label, native in build.natives.items():
        lane = folder / (label + "-packed")
        lane.mkdir(parents=True, exist_ok=True)
        bench = build.tree(label, "packed")
        checked = bench / "btree-page-split/owned.vive"
        unit = emit(native, checked, "online_owner_image", "vive_owner_pages", granted=True)
        (lane / "owner_unit.c").write_text(unit)
        exe = compile_probe(native, lane, bench / "btree-page-split/owner_host.c", flags=["-DONLINE_OWNER"])
        observed = []
        for line in observe(exe, tape):
            header, events = line.split(" |")
            observed.append([*map(int, header.split()), [list(map(int, event.split(":"))) for event in events.split()]])
        compare(observed, original, label + "-packed-owners")
        results.append(dict(issuer=label, ordinary=metrics["histories"], denied=metrics["denied_attempts"],
                            returned_offers=metrics["returned_offers"], resident_owners=metrics["original_residents"],
                            previously_divided_leaf=metrics["preserved_two_nonempty_children"]))
    return results
