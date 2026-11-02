#!/usr/bin/env python3
"""Measure the original two PCM24 export objects, their archive and the registered FFmpeg builds."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from benchmarks.studies.ffmpeg.reservation_products.sdk import recipe

PORT = "e60435bcabef21a541954ec597a77a9e815063cc"
ISSUER = "88f4d5bec7825ea1a3f4f18b4b84d7dade904a54"
UPSTREAM = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
REPORT = "ports/ffmpeg/results/pcm24/upstream-benchmark.json"
PORT_FILES = ("ports/ffmpeg/pcm24.vive", "ports/ffmpeg/reference.py", "ports/ffmpeg/fixtures.py", REPORT,
              *("ports/ffmpeg/upstream/" + f for f in ("build.py", "pcm24_build.py", "pcm24_bench.py",
                "pcm24.patch", "pcm24_vive.h", "pcm24_frame.h", "pcm24.md", "pcm24_timing.c", "y4m_build.py")))


def source(repo, cache):
    target = cache / "source"
    if (target / "revision").is_file() and (target / "revision").read_text().strip() == PORT:
        return target
    package = {"core/lakefile.toml", "core/lake-manifest.json", "core/lean-toolchain",
               "core/std/structural_keys.vive", "core/Vive.lean", "core/NativeMain.lean"}
    files = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "--name-only", ISSUER, "core"],
                                    text=True).splitlines()
    issuer = [p for p in files if p in package or p.startswith("core/runtime/")
              or p.startswith("core/Vive/") and p.endswith(".lean")]
    snapshot = {"revision": PORT, "files": PORT_FILES, "git_files": {ISSUER: issuer}}
    return stage_snapshot(repo, cache, "source", PORT, snapshot)


def source_build(args, tree, original):
    builds = args.cache / "products"
    if all((builds / role / "ffmpeg").is_file() and (builds / role / "libavcodec/pcm.o").is_file()
           for role in ("stock", "vive")):
        return builds
    compiler = args.native_c or tree / "core/.lake/build/bin/nativeC"
    if not compiler.is_file():
        subprocess.run([args.lake, "build", "nativeC"], cwd=tree / "core", check=True)
    archive = args.archive or args.cache / "n8.1.1.tar.gz"
    if not archive.is_file():
        with tempfile.TemporaryDirectory(dir=archive.parent) as temp:
            download = Path(temp) / "upstream.tar.gz"
            subprocess.run(["curl", "-fLsS", f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{UPSTREAM}",
                            "-o", download], check=True)
            download.rename(archive)
    for role in ("stock", "vive"):
        if not (builds / role / "ffmpeg").is_file():
            original.build(builds, archive, role, compiler, args.cc, args.jobs, args.cache / "unused-reference")
    return builds


def registered_object(build, folder, upstream, cc):
    kept = build / "libavcodec/pcm.o"
    if kept.is_file():
        return kept, "present in SDK"
    folder.mkdir(parents=True, exist_ok=True)
    obj = folder / "pcm.o"
    command = recipe(build, "libavcodec/pcm.o", "src/libavcodec/pcm.c")
    command[0] = cc
    for flag, value in (("-o", obj), ("-MF", folder / "pcm.d"), ("-MT", obj)):
        command[command.index(flag) + 1] = str(value)
    command[1:1] = ["-I" + str(upstream)]
    subprocess.run(command, cwd=build, check=True)
    (folder / "command.json").write_text(json.dumps(command, indent=2) + "\n")
    return obj, "reissued from the retained FFmpeg make recipe"


def observe(builds, cache, upstream, original, entries, cc, historical, retained):
    link = builds / "link"
    archive = link / "libvive_pcm24.a"
    members = {}
    with tempfile.TemporaryDirectory(dir=cache) as temp:
        for entry in entries:
            name = entry + ".o"
            member = Path(temp) / name
            member.write_bytes(subprocess.check_output(["ar", "p", archive, name]))
            loose = link / name
            if loose.is_file() and member.read_bytes() != loose.read_bytes():
                raise ValueError(f"{name} differs from the measured archive member")
            members[name] = {"file_bytes": member.stat().st_size, "text_bytes": original.text_size(member)}
    observations = {}
    for role in ("stock", "vive"):
        build = builds / role
        program = build / "ffmpeg"
        flags = original.configured(program)
        if ("--enable-libvive-pcm24" in flags) != (role == "vive"):
            raise ValueError(f"{role} does not have the original registered PCM24 configuration")
        obj, origin = registered_object(build, cache / "registered-objects" / role, upstream, cc)
        # A complete packet carries the two extreme wire values and zero through both registered callbacks.
        wire = bytes.fromhex("8000007fffff000000010203fffffe")
        argv = [program, "-v", "error", "-f", "s24be", "-ar", "48000", "-ac", "1", "-i", "pipe:0",
                "-c:a", "pcm_s24be", "-f", "s24be", "pipe:1"]
        if subprocess.run(argv, input=wire, stdout=subprocess.PIPE, check=True).stdout != wire:
            raise ValueError(f"{role} did not return the original PCM24 wire values")
        observations[role] = {"pcm_object_file_bytes": obj.stat().st_size, "pcm_text_bytes": original.text_size(obj),
                              "ffmpeg_file_bytes": program.stat().st_size, "pcm_object_origin": origin,
                              "verified_wire_bytes": len(wire)}
    observations["vive"].update({"archive_file_bytes": archive.stat().st_size, "members": members})
    return {"source": PORT, "issuer": ISSUER, "ffmpeg": UPSTREAM, "host": platform.platform(),
            "current_cc": subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
            "product_origin": "retained SDK" if retained else "public source build",
            "historical_cc": historical["compiler"], "historical_sizes": historical["sizes"],
            "measured_sizes": observations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/ffmpeg/historical/pcm24-artifacts")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--retained-sdk", type=Path, help="Read the original pcm24_build.py stock/vive/link directory")
    parser.add_argument("--archive", type=Path, help="FFmpeg codeload archive at the original upstream commit")
    parser.add_argument("--native-c", type=Path, help="Already-built 88f4d5bec exporter")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    tree = source(args.repo.resolve(), args.cache)
    if args.stage_only:
        print(tree)
        return
    upstream = tree / "ports/ffmpeg/upstream"
    sys.path.insert(0, str(upstream))
    import pcm24_build
    import pcm24_bench
    builds = args.retained_sdk.resolve() if args.retained_sdk else source_build(args, tree, pcm24_build)
    historical = json.loads((tree / REPORT).read_text())
    result = observe(builds, args.cache, upstream, pcm24_bench, pcm24_build.ENTRIES,
                     args.cc, historical, bool(args.retained_sdk))
    output = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
