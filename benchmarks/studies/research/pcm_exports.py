"""Replay the checked PCM producer-form and bit-reversal artifact studies."""
import ctypes as ct
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import time

from .common import ROOT
from .reference import older_core

FIXED = "78e39b8cf104a94437d11b457ddf96b4c22c33b2"
FAMILY = "f623f4497d45d55a3c31a6278440f2bcfba1f3be"
INLINE_BITS = "758fb299002dcd6120154f520bf48bd32abaace2"
SHARED_BITS = "089c77bda2af8abf8f7d5e6777a54d92bcb68d04"
LINEAR = "ports/ffmpeg/pcm/linear.vive"
LAYOUTS = "core/std/byte_layouts.vive"
BIT_MODULE = "core/std/bit_reverse.vive"
BIT_SOURCES = {"special": "ports/ffmpeg/pcm/special/samples.vive", "s302m": "ports/ffmpeg/pcm/s302m/aes3.vive"}


def original(revision, path):
    return subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=ROOT)


def stage(directory, revision, paths, core):
    for relative in paths:
        path = directory / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        data = original(revision, relative)
        if not older_core(core):
            data = data.removeprefix(b"import storage\n")
        path.write_bytes(data)
    return directory / paths[0]


def export_linear(core, source, entries, output=None):
    native = core / ".lake/build/bin/nativeC"
    for entry in entries:
        cmd = [native, "export", source, entry, "vive_" + entry]
        if output is None:
            subprocess.run(cmd, cwd=core, stdout=subprocess.DEVNULL, check=True)
        else:
            with (output / (entry + ".c")).open("wb") as dst:
                subprocess.run(cmd, cwd=core, stdout=dst, check=True)


def compile_objects(directory, entries, core, cc, prefix=""):
    sizes = {}
    for entry in entries:
        source = directory / (prefix + entry + ".c")
        obj = source.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime", "-c", source, "-o", obj], check=True)
        sizes[entry] = {"c_bytes": source.stat().st_size, "object_bytes": obj.stat().st_size}
    return {"entries": sizes, "totals": {metric: sum(row[metric] for row in sizes.values())
                                         for metric in ("c_bytes", "object_bytes")}}


def compare_units(left, right, entries, prefix=""):
    rows = {}
    for entry in entries:
        rows[entry] = {metric: (left / (prefix + entry + ext)).read_bytes() ==
                               (right / (prefix + entry + ext)).read_bytes()
                       for metric, ext in [("same_c", ".c"), ("same_object", ".o")]}
    return {"entries": rows, "identical_c": sum(row["same_c"] for row in rows.values()),
            "identical_objects": sum(row["same_object"] for row in rows.values())}


def check_maps(directory, entries, cc):
    # Exercise the full public map, including its independent scalar byte-order oracle.
    shared = directory / ("maps.dylib" if sys.platform == "darwin" else "maps.so")
    subprocess.run([cc, "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    *(directory / (entry + ".o") for entry in entries), "-o", shared], check=True)
    lib = ct.CDLL(str(shared)); word = ct.c_uint64
    counts = {"accepted": 0, "refused": 0}
    for entry in entries:
        kind, order = ("8", "ll") if entry == "pcm_u8" else entry.split("_")[1:]
        widths = {"unpack24": (3, 4), "pack24": (4, 3)}
        iw, ow = widths[kind] if kind in widths else (int(kind) // 8,) * 2
        endian = {"l": "little", "b": "big"}
        fn = getattr(lib, "vive_" + entry)
        fn.restype = ct.c_bool
        fn.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t, word, ct.POINTER(word)]
        src = (ct.c_ubyte * (5 * iw + 2))(*range(5 * iw + 2))
        target = (ct.c_ubyte * (5 * ow + 3))()
        for bias in (0, 1 << (8 * min(iw, ow) - 1)):
            target[:] = bytes([0xa5]) * len(target)
            expected = bytearray()
            for pos in range(1, 1 + 5 * iw, iw):
                sample = int.from_bytes(bytes(src[pos:pos + iw]), endian[order[0]])
                if kind == "pack24": sample >>= 8
                sample ^= bias
                if kind == "unpack24": sample <<= 8
                expected.extend(sample.to_bytes(ow, endian[order[1]]))
            written = word(73)
            if not fn(ct.byref(src, 1), 5 * iw, ct.byref(target, 1), 5 * ow, bias, ct.byref(written)) or \
                    written.value != len(expected) or bytes(target) != b"\xa5" + expected + b"\xa5\xa5":
                raise ValueError(f"{entry}: positive map disagrees with its scalar sample model")
            counts["accepted"] += 1
        written = word(73)
        if not fn(ct.byref(src, 1), 0, ct.byref(target, 1), 0, 0, ct.byref(written)) or written.value != 0:
            raise ValueError(f"{entry}: empty map failed")
        counts["accepted"] += 1
        original_dst, original_src = bytes(target), bytes(src)
        refusals = [(ct.byref(target, 1), 5 * iw, 5 * ow - 1), (ct.byref(src, 1), iw, ow)]
        if iw > 1:
            refusals.append((ct.byref(target, 1), 5 * iw - 1, 5 * ow))
        for dst, size, capacity in refusals:
            written = word(73)
            if fn(ct.byref(src, 1), size, dst, capacity, 0, ct.byref(written)) or \
                    written.value != 73 or bytes(target) != original_dst or bytes(src) != original_src:
                raise ValueError(f"{entry}: refused map changed output")
            counts["refused"] += 1
    return counts


def bit_sizes(out, core, cc, check_only):
    manifest = json.loads((ROOT / "ports/ffmpeg/pcm/bit-reverse-results.json").read_text())["emission"]
    result = {}
    for family, path in BIT_SOURCES.items():
        names = (["daud_encode_l"] if family == "special" else ["aes3_pack"]) if check_only else list(manifest[family])
        rows = {}
        for label, rev in [("inline", INLINE_BITS), ("shared", SHARED_BITS)]:
            directory = out / family / label
            files = [path, LAYOUTS] if family == "special" else [path]
            if label == "shared": files.append(BIT_MODULE)
            source = stage(directory / "sources", rev, files, core)
            cmd = [core / ".lake/build/bin/nativeC", "export-many", source, directory,
                   *(arg for name in names for arg in (name, "vive_" + name))]
            subprocess.run(cmd, cwd=core, check=True)
            rows[label] = compile_objects(directory, names, core, cc, "vive_")
        rows["comparison"] = compare_units(out / family / "inline", out / family / "shared", names, "vive_")
        result[family] = rows
    return result


def run(out, args):
    import tiktoken

    selected = args.core.resolve()
    before = args.before_core.resolve() if args.before_core else None
    cc = os.environ.get("CC", "clang")
    fixed = original(FIXED, LINEAR)
    all_names = [line.split()[1] for line in fixed.decode().splitlines() if line.startswith("map ")]
    names = ["pcm_u8", "pcm_16_lb", "pcm_64_bl"] if args.check_only else all_names
    arms = {"new-fixed": (selected, FIXED, [LINEAR]), "family": (selected, FAMILY, [LINEAR, LAYOUTS])}
    if before:
        arms = {"fixed": (before, FIXED, [LINEAR]), **arms}
    outputs = {}; programs = {}
    for label, (core, revision, files) in arms.items():
        directory = out / label
        source = stage(directory / "sources", revision, files, core)
        programs[label] = (core, source)
        export_linear(core, source, names, directory)
        outputs[label] = compile_objects(directory, names, core, cc)
        outputs[label]["correctness"] = check_maps(directory, names, cc)
    comparisons = {"family_vs_new_fixed": compare_units(out / "new-fixed", out / "family", names)}
    if before:
        comparisons["new_fixed_vs_fixed"] = compare_units(out / "fixed", out / "new-fixed", names)
    clocks = []
    if not args.check_only:
        # Artifact generation above warms each arm. Rotate order across the blocks.
        labels = list(arms)
        for block in range(args.samples):
            start = block % len(labels)
            order = labels[start:] + labels[:start]
            if block // len(labels) % 2: order.reverse()
            for position, label in enumerate(order):
                begin = time.perf_counter_ns()
                export_linear(*programs[label], names)
                clocks.append({"block": block, "position": position, "arm": label,
                               "wall_ns_21_fresh_exports": time.perf_counter_ns() - begin})
    issuers = {"after": selected, **({"before": before} if before else {})}
    forms = {"explicit": fixed, "family": original(FAMILY, LINEAR), "layout_sets": original(FAMILY, LAYOUTS),
             "shared_bit_module": original(SHARED_BITS, BIT_MODULE)}
    for label, path in BIT_SOURCES.items():
        forms[label + "_inline"] = original(INLINE_BITS, path)
        forms[label + "_shared"] = original(SHARED_BITS, path)
    encodings = {name: tiktoken.get_encoding(name) for name in ("o200k_base", "cl100k_base")}
    source_counts = {label: {"bytes": len(data), **{name: len(enc.encode(data.decode()))
                                                    for name, enc in encodings.items()}}
                     for label, data in forms.items()}
    return {"sources": {"explicit": f"{FIXED}:{LINEAR}", "family": f"{FAMILY}:{LINEAR}",
                        "layout_sets": f"{FAMILY}:{LAYOUTS}", "inline_bits": INLINE_BITS, "shared_bits": SHARED_BITS},
            "historical_source_counts": source_counts, "tokenizer_version": tiktoken.__version__,
            "issuers": {k: subprocess.check_output(["git", "-C", core, "rev-parse", "HEAD"], text=True).strip()
                        for k, core in issuers.items()},
            "compiler": subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
            "method": "Each timed sample launches nativeC export 21 times and discards stdout. The timer includes process startup. Generated C/object sizes, native map checks and inline/shared bit-reversal comparisons are outside this timer. Only the retired storage header is removed for an issuer using the unified loader.",
            "qualification": "Three representative map exports and one bit-reversal consumer per producer" if args.check_only else
                             "All 21 linear maps and all 18 original bit-reversal producer exports",
            "linear_exports_checked": names, "full_linear_export_count": len(all_names),
            "exports_per_timed_sample": len(names) if clocks else None,
            "objects": outputs, "comparisons": comparisons, "samples": clocks,
            "median_wall_ns": {k: median(r["wall_ns_21_fresh_exports"] for r in clocks if r["arm"] == k)
                               for k in arms} if clocks else {},
            "bit_reversal_sizes": {k: bit_sizes(out / "bits" / k, core, cc, args.check_only) for k, core in issuers.items()}}
