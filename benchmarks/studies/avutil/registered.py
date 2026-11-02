"""Run the archived clients against stock FFmpeg and the checked public registrations."""
import argparse
from contextlib import contextmanager, nullcontext
import fcntl
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from statistics import median
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
SUBJECTS = HERE / "subjects"
sys.path.insert(0, str(ROOT))
from benchmarks.measure import host
from benchmarks.source_patches import apply_patch

sys.path.insert(0, str(ROOT / "ports/ffmpeg"))
from avutil.local_exports import archive_exports, embed_exports

def local_exporter(core, work, issuer_tools=None):
    # Use the issuer's own host-header packaging when comparing compilers.
    # Sparse compiler worktrees may not materialize the FFmpeg tools.
    if issuer_tools:
        return runpy.run_path(str(issuer_tools / "local_exports.py"))["embed_exports"]
    if (core / "runtime/vive_core.h").is_file():
        return embed_exports
    folder = work / "issuer-tools"
    folder.mkdir()
    for name in ("local_exports.py", "local_exports.h"):
        repo_path = "ports/ffmpeg/avutil/" + name
        (folder / name).write_text(run(["git", "-C", core, "show", "HEAD:" + repo_path]))
    return runpy.run_path(str(folder / "local_exports.py"))["embed_exports"]


def run(argv, *, cwd=None):
    result = subprocess.run([str(x) for x in argv], cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(shlex.join(map(str, argv)) + "\n" + (result.stderr or result.stdout)[-3500:])
    return result.stdout


def shared_repo():
    return Path(run(["git", "-C", ROOT, "rev-parse", "--path-format=absolute", "--git-common-dir"]).strip()).parent


@contextmanager
def lock(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a") as held:
        fcntl.flock(held, fcntl.LOCK_EX)
        yield


def source(args):
    if args.source:
        return args.source.resolve()
    archive_dir = "FFmpeg-" + PIN
    existing = shared_repo() / ".research-cache/ffmpeg" / archive_dir
    if (existing / "configure").is_file():
        return existing
    dest = args.cache / archive_dir
    with lock(args.cache / "source.lock"):
        if not (dest / "configure").is_file():
            with tempfile.TemporaryDirectory(dir=args.cache) as tmp:
                tar = Path(tmp) / "ffmpeg.tar.gz"
                urllib.request.urlretrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + PIN, tar)
                with tarfile.open(tar) as archive:
                    archive.extractall(tmp, filter="data")
                (Path(tmp) / archive_dir).rename(dest)
    return dest


def stock(args, upstream, *, target_features=False, optflags="-O2"):
    if args.stock_build:
        return args.stock_build.resolve()
    version = run([args.cc, "-dumpversion"]).strip()
    target = run([args.cc, "-dumpmachine"]).strip()
    profile = ""
    if target_features or optflags != "-O2":
        architecture = "target" if target_features else "portable"
        profile = f"-{Path(args.cc).name}-{architecture}-{optflags[1:]}"
    out = args.cache / f"stock-{target}-{version}{profile}"
    assembly = "--disable-x86asm" if target_features else "--disable-asm"
    with lock(args.cache / (out.name + ".lock")):
        out.mkdir(exist_ok=True)
        if not (out / "ffbuild/config.mak").exists():
            run([upstream / "configure", "--disable-everything", "--disable-programs", "--disable-doc",
                 "--disable-autodetect", "--disable-network", assembly, "--disable-shared",
                 "--enable-static", "--disable-avdevice", "--disable-avformat", "--disable-swscale",
                 "--disable-swresample", "--disable-avcodec", "--optflags=" + optflags, "--cc=" + args.cc], cwd=out)
        run(["make", "-j" + str(args.jobs), "libavutil/libavutil.a", "libavfilter/framepool.o"], cwd=out)
    return out


# C translation unit, public registration switch, adapter header, declaration
# header, and original source groups. Only foreign-declaring modules are granted.
PACKAGES = {
    "channels": ("channel_layout", "CHANNELS", "vive_channels_adapter.h", "vive_channels.h",
                 [("names.vive", False), ("layout.vive", False), ("labels.vive", False)]),
    "fifo": ("fifo", "FIFO", "fifo_vive.h", "vive_fifo.h", [("fifo.vive", True)]),
    "audio_fifo": ("audio_fifo", "AUDIO_FIFO", "audio_fifo_vive.h", "vive_audio_fifo.h", [("audio_fifo.vive", True)]),
    "samplefmt": ("samplefmt", "SAMPLEFMT", "samplefmt_vive.h", "vive_samplefmt.h",
                  [("format.vive", False), ("bytes.vive", False), ("samples.vive", True)]),
    "buffer": ("buffer", "BUFFER", "buffer_vive.h", "vive_buffer.h", [("buffer.vive", True), ("bytes.vive", False)]),
    "pool": ("buffer", "BUFFER_POOL", "buffer_pool_vive.h", "vive_buffer_pool.h", [("pool.vive", True)]),
    "frame": ("frame", "FRAME", "frame_vive.h", "vive_frame.h", [("frame.vive", True)]),
}
ORIGINAL = {"pool": "buffer_pool", "channels": "channel_layout"}
PROFILES = {"frame": ["frame"], "pool": ["pool"], "combined": ["buffer", "pool", "frame"],
            "buffer": ["buffer"], "channels": ["channels"], "fifo": ["fifo", "audio_fifo"], "samplefmt": ["samplefmt"]}


def member_patches(work, packages):
    for name in sorted(packages, key=lambda item: item != "pool"):
        unit = PACKAGES[name][0]
        patch = SUBJECTS / ORIGINAL.get(name, name) / "ffmpeg.patch"
        yield work, patch, "--unidiff-zero", "--include=libavutil/" + unit + ".c"


def public_roots(src, header):
    declared = set(re.findall(r"\bbool\s+vive_(\w+)\s*\(", header.read_text()))
    return [name for name in re.findall(r"^proc (\w+) ", src.read_text(), re.M) if name in declared]


def registration(args, upstream, stock_build, work, package, linkage, core, *, packages=None, issuer_tools=None, native_tool=None, adapters=None):
    selected = packages or PROFILES[package]
    patched = work / "libavutil"
    patched.mkdir()
    units = sorted({PACKAGES[name][0] for name in selected})
    for unit in units:
        shutil.copyfile(upstream / "libavutil" / (unit + ".c"), patched / (unit + ".c"))
    for directory, patch, *flags in member_patches(work, selected):
        apply_patch(directory, patch, *flags)

    native, runtime = native_tool or core / ".lake/build/bin/nativeC", core / "runtime"
    storage = not (runtime / "vive_core.h").is_file()
    flags = ["-O3" if linkage == "external-o3" else "-O2", "-fPIC"]
    if linkage == "lto":
        flags.append("-flto")
    include = ["-DHAVE_AV_CONFIG_H", "-DBUILDING_avutil", "-I", stock_build, "-I", upstream, "-I", upstream / "libavutil", "-I", runtime]
    archives = []
    embed = local_exporter(core, work, issuer_tools) if linkage == "local" else None
    for name in selected:
        unit, switch, adapter_name, header_name, modules = PACKAGES[name]
        canonical = SUBJECTS / ORIGINAL.get(name, name)
        folder = work / name
        folder.mkdir()
        original_header = header_name
        if name == "frame":
            # The unified Core runtime also supplies vive_frame.h. Both headers
            # need independent names and include guards in the registered TU.
            header_name = "avutil_vive_frame.h"
        header, adapter = folder / header_name, folder / adapter_name
        header_text = (canonical / original_header).read_text()
        if name == "frame":
            header_text = header_text.replace("VIVE_FRAME_H", "VIVE_AVUTIL_FRAME_H")
        header.write_text(header_text)
        adapter_source = (adapters or {}).get(name, canonical / adapter_name)
        adapter.write_text(adapter_source.read_text().replace("<" + original_header + ">", "<" + header_name + ">"))
        groups = []
        for filename, trusted in modules:
            original = canonical / filename
            src = original
            if storage:
                src = folder / filename
                src.write_text("import storage\nimport " + os.path.relpath(original, folder) + "\n")
            groups.append((src, public_roots(original, header), [original] if trusted else []))
        if linkage == "local":
            if "VIVE_FFMPEG_HOST_PROTOTYPES_ONLY" not in header_text:
                roots = [root for _, names, _ in groups for root in names]
                pattern = r"(?m)^bool vive_(?:" + "|".join(roots) + r")\([^;]*;"
                header.write_text(re.sub(pattern, lambda m: "#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY\n" +
                                         m[0] + "\n#endif", header_text))
            macro = "VIVE_POOL_ROOTS" if name == "pool" else "VIVE_" + switch + "_ROOTS"
            text = adapter.read_text()
            if macro not in text:
                text = text.replace(f"#include <{header_name}>", f"#ifndef {macro}\n#define {macro} <{header_name}>\n#endif\n#include {macro}")
                adapter.write_text(text)
            embed(adapter, native, runtime, macro, header_name, groups)
        else:
            archives.append(archive_exports(folder, native, runtime, args.cc, header_name,
                                            "checked.a", groups, flags=flags))
        include.extend(["-I", folder, "-DCONFIG_LIBVIVE_" + switch + "=1"])

    objects = []
    for unit in units:
        obj = work / (unit + ".o")
        run([args.cc, *flags, *include, "-std=c11", "-D_DARWIN_C_SOURCE", "-D_POSIX_C_SOURCE=200809L",
             "-c", patched / (unit + ".c"), "-o", obj])
        objects.append(obj)
    runtime_obj = work / "runtime.o"
    run([args.cc, *flags, "-std=c11", "-pthread", "-I", runtime, "-c", runtime / "runtime.c", "-o", runtime_obj])
    imports = {}
    for unit, obj in zip(units, objects, strict=True):
        symbols = subprocess.run([shutil.which("llvm-nm") or "nm", "-u", obj], text=True, capture_output=True)
        imports[unit] = {"object_file_bytes": obj.stat().st_size}
        if symbols.returncode or "plugin needed" in symbols.stderr:
            imports[unit]["symbol_table_diagnostic"] = symbols.stderr.strip()
        else:
            imports[unit]["undefined_vive_symbols"] = sorted(set(re.findall(r"\b_?(vive_\w+)\b", symbols.stdout)))
    return [*objects, *archives, runtime_obj], flags, imports


def clients(package):
    if package == "frame":
        return [("frame", SUBJECTS / "frame/cost.c", False, ["video", "audio"])]
    if package == "pool":
        return [("pool", SUBJECTS / "buffer_pool/frame_cost.c", True, ["video", "audio"])]
    if package == "combined":
        return clients("frame") + clients("pool")
    names = {"channels": ["parse-known", "parse-numeric", "render-known", "render-other", "describe-known", "describe-other"],
             "buffer": ["refs", "mask", "allocation", "resize", "replace"], "fifo": ["0", "1", "2", "3", "4", "5"],
             "samplefmt": ["s16", "s32p", "u8p"]}
    return [(package, HERE / (package + "_stage.c"), False, names[package])]


def link_clients(args, upstream, build, work, objects, flags, libraries):
    executables = {}
    for name, client, framepool, modes in clients(args.package):
        exe = work / (name + "-stage")
        extra = [build / "libavfilter/framepool.o"] if framepool else []
        linker = ["-fuse-ld=lld"] if "-flto" in flags and sys.platform == "linux" and shutil.which("ld.lld") else []
        run([args.cc, *flags, *linker, "-std=c11", "-D_DARWIN_C_SOURCE", "-D_POSIX_C_SOURCE=200809L",
             "-I", build, "-I", upstream, client, *objects, *extra, build / "libavutil/libavutil.a",
             *libraries, "-o", exe])
        for mode in modes:
            executables[name, mode] = exe
    return executables


def timed(stage, executable, mode, count):
    begin = time.perf_counter_ns()
    output = run([executable, mode, count]).strip().split()
    result = {"stage_ns": int(output.pop()), "process_wall_ns": time.perf_counter_ns() - begin}
    if stage == "fifo":
        result["thread_cpu_ns"] = int(output.pop())
    result["observations"] = output
    return result


def measure(products, count, requested_blocks):
    arms = list(products)
    blocks = requested_blocks or len(arms)
    samples, summaries = [], []
    for case_index, (stage, mode) in enumerate(products["stock"]):
        expected = timed(stage, products["stock"][stage, mode], mode, count)["observations"]
        ratios = {arm: [] for arm in arms[1:]}
        for block in range(blocks):
            offset = (block + case_index) % len(arms)
            paired = {}
            for position, arm in enumerate(arms[offset:] + arms[:offset]):
                result = timed(stage, products[arm][stage, mode], mode, count)
                if result["observations"] != expected:
                    raise RuntimeError(f"{arm} {stage}/{mode}: {result['observations']} != {expected}")
                samples.append({"stage": stage, "mode": mode, "arm": arm, "block": block,
                                "position": position, **result})
                paired[arm] = result["stage_ns"]
            for arm in ratios:
                if paired["stock"] and paired[arm]:
                    ratios[arm].append(paired[arm] / paired["stock"])
        summaries.append({"stage": stage, "mode": mode, "stage_clock": {"channels": "process_cpu", "frame": "monotonic_raw", "pool": "monotonic_raw"}.get(stage, "monotonic"),
                          "observations": expected, "blocks": blocks,
                          "nonzero_paired_blocks": {arm: len(v) for arm, v in ratios.items()},
                          "median_stage_over_stock": {arm: median(v) if v else None for arm, v in ratios.items()}})
    return samples, summaries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", choices=PROFILES)
    parser.add_argument("--source", type=Path, help="FFmpeg source at the documented 8.1.1 pin")
    parser.add_argument("--stock-build", type=Path, help="existing stock libavutil.a and framepool.o from this source")
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/microbench/avutil")
    parser.add_argument("--core", type=Path, default=ROOT / "core", help="built compiler and its runtime")
    parser.add_argument("--before-core", type=Path, help="also build the earlier compiler registration")
    parser.add_argument("--revision", help="revision of a portable after-compiler bundle")
    parser.add_argument("--before-revision", help="revision of a portable before-compiler bundle")
    parser.add_argument("--before-tools", type=Path, help="earlier issuer’s local_exports.py and header for a portable compiler")
    parser.add_argument("--linkage", choices=("external", "local", "external-o3", "lto"), action="append")
    parser.add_argument("--count", type=int, help="operations per process (32 frames, 512 FIFO exchanges, 2,048 channel calls by default)")
    parser.add_argument("--blocks", type=int, help="balanced blocks (default: one complete arm rotation)")
    parser.add_argument("--out", type=Path, help="retain generated C, objects and stage executables in a new directory")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--cpu", type=int, help="pin stage clients to one Linux CPU")
    parser.add_argument("--lake", help="Lake executable for a compiler checkout without nativeC")
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    if args.blocks is not None and args.blocks < 1:
        parser.error("--blocks must be positive")
    if args.count is None:
        args.count = {"fifo": 512, "channels": 2048}.get(args.package, 32)
    if args.count < 1:
        parser.error("--count must be positive")
    if args.package in ("pool", "combined") and args.count < 8:
        parser.error("the frame pool retains eight live frames, so --count must be at least 8")
    args.cache = args.cache.resolve()
    cores = {"after": args.core.resolve()}
    if args.before_core:
        cores["before"] = args.before_core.resolve()
    supplied = {"after": args.revision, "before": args.before_revision}
    revisions = {arm: supplied[arm] or run(["git", "-C", core, "rev-parse", "HEAD"]).strip() for arm, core in cores.items()}
    upstream = source(args)
    build = stock(args, upstream)
    config = (build / "ffbuild/config.mak").read_text()
    libraries = shlex.split(re.search(r"^EXTRALIBS-avutil=(.*)$", config, re.M)[1])
    for core in cores.values():
        if not (core / ".lake/build/bin/nativeC").is_file():
            sys.path.insert(0, str(ROOT))
            from benchmarks.build import lake_for
            run([lake_for(core, args.lake), "build", "nativeC"], cwd=core)
    products, linkage_evidence = {}, {}
    if args.out:
        args.out.mkdir(parents=True)
    destination = nullcontext(args.out) if args.out else tempfile.TemporaryDirectory(prefix="vive-avutil-stage-")
    with destination as temporary:
        scratch = Path(temporary).resolve()
        products["stock"] = link_clients(args, upstream, build, scratch, [], ["-O2"], libraries)
        for arm, core in cores.items():
            for linkage in args.linkage or ["external", "local"]:
                label = arm + "-" + linkage
                work = scratch / label
                work.mkdir()
                objects, flags, imports = registration(args, upstream, build, work, args.package, linkage, core,
                                                       issuer_tools=args.before_tools if arm == "before" else None)
                products[label] = link_clients(args, upstream, build, work, objects, flags, libraries)
                linkage_evidence[label] = imports
        machine = host(args.cpu)
        samples, summaries = measure(products, args.count, args.blocks)
    print(json.dumps({"ffmpeg_revision": PIN, "host": machine, "cc": run([args.cc,"--version"]).splitlines()[0],
                      "core_revisions": revisions,
                      "count": args.count, "linkage": linkage_evidence, "summaries": summaries, "samples": samples}, indent=2))


if __name__ == "__main__":
    main()
