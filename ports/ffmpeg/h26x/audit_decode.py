"""Record native C functions and branches exercised by software AVC, HEVC or VVC decoding in an existing Clang build."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess


SHARED = {"cabac", "golomb", "h274", "aom_film_grain", "error_resilience", "mpegutils",
          "parser", "startcode", "atsc_a53", "itut35"}


def llvm_tool(name, directory):
    if directory:
        return directory / name
    path = shutil.which(name)
    if path:
        return path
    return subprocess.check_output(["xcrun", "-f", name], text=True).strip()


def codec_unit(unit, codec):
    if unit.parts[0] == "libavformat":
        return unit.stem in (codec + "dec", "rawdec")
    if unit.parts[0] != "libavcodec":
        return False
    if unit.stem.startswith((codec, "videodsp")) or unit.stem in SHARED:
        return True
    if codec in {"hevc", "vvc"} and (codec in unit.parts or unit.stem.startswith("h2645")):
        return True
    if codec == "vvc":
        return "h26x" in unit.parts or unit.stem.startswith(("cbs_h266", "cbs_h2645", "h26x"))
    return codec == "hevc" and unit.stem.startswith("dovi")


def instrument(build, out, codec, callers):
    src = build / "src"
    units = []
    for library in ("libavcodec", "libavformat", "libavutil"):
        for obj in sorted((build / library).rglob("*.o")):
            unit = obj.relative_to(build)
            if "tests" in unit.parts or not (codec_unit(unit, codec) or str(unit.with_suffix("")) in callers):
                continue
            if (src / unit.with_suffix(".c")).is_file():
                units.append(str(unit))
    recipes = subprocess.check_output(
        ["make", "-sn", "V=1", *[arg for unit in units for arg in
         ("-W", str(Path("src") / Path(unit).with_suffix(".c")))],
         *units, "-W", "libavcodec/libavcodec.a", "ffmpeg_g"], cwd=build, text=True)
    jobs = {}
    for line in recipes.splitlines():
        if " -o " not in line:
            continue
        cmd = shlex.split(line)
        target = cmd[cmd.index("-o") + 1]
        if target in units or target == "ffmpeg_g":
            jobs[target] = cmd

    def compile_unit(unit):
        cmd = jobs[unit].copy()
        obj = out / "objects" / unit
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd[cmd.index("-o") + 1] = obj
        if "-MF" in cmd:
            cmd[cmd.index("-MF") + 1] = obj.with_suffix(".d")
        subprocess.run([*cmd, "-fprofile-instr-generate", "-fprofile-update=atomic", "-fcoverage-mapping"],
                       cwd=build, check=True)
        return obj

    with ThreadPoolExecutor() as workers:
        objects = list(workers.map(compile_unit, units))
    executable = out / f"ffmpeg-{codec}-profile"
    link = jobs["ffmpeg_g"].copy()
    link[link.index("ffmpeg_g")] = executable
    before = next(i for i, arg in enumerate(link) if str(arg).endswith(".o"))
    link[before:before] = ["-fprofile-instr-generate", *objects]
    subprocess.run(link, cwd=build, check=True)
    return executable, units


def exercise(build, executable, out, samples, codec, threads, stream_map, reference=None):
    profiles, observations = [], []
    for i, (sample, pipe, thread_type) in enumerate(samples):
        input_args = ["-f", codec, "-i", "pipe:0"] if pipe else ["-i", str(sample)]
        threading = ["-thread_type", thread_type] if thread_type else []
        command = ["-nostdin", "-v", "error", "-xerror", "-hwaccel", "none", "-threads", str(threads),
                   *threading, *input_args, "-map", stream_map, "-an", "-bitexact", "-f", "framecrc", "-"]
        data = sample.read_bytes() if pipe else None
        profile = out / f"sample-{i}.profraw"
        control = subprocess.check_output([build / "ffmpeg", *command], input=data)
        observed = subprocess.check_output([executable, *command], input=data,
                                           env={**os.environ, "LLVM_PROFILE_FILE": str(profile)})
        if control != observed:
            raise ValueError(f"Instrumented and uninstrumented frame checksums differ for {sample}")
        if reference and subprocess.check_output([reference, *command], input=data) != observed:
            raise ValueError(f"Reference and instrumented frame checksums differ for {sample}")
        observations.append({"sample": str(sample), "transport": "pipe" if pipe else "file",
                             "thread_type": thread_type,
                             "frames": sum(row.partition(b",")[0].strip().isdigit() for row in control.splitlines())})
        profiles.append(profile)
    return profiles, observations


def source_name(raw, build):
    path = Path(raw)
    if not path.is_absolute():
        path = build / path
    path = path.resolve()
    source = (build / "src").resolve()
    if path.is_relative_to(source):
        return "ffmpeg-tree", str(path.relative_to(source))
    if path.is_relative_to(build.resolve()):
        return "build", str(path.relative_to(build.resolve()))
    return "adapter-or-header", str(path)


def audit(args):
    build, out = args.build.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    callers = set(json.loads(args.caller_map.read_text())) if args.caller_map else set()
    executable, units = instrument(build, out, args.codec, callers)
    inputs = [(p, False) for p in args.sample] + [(p, True) for p in args.pipe]
    samples = ((p, pipe, mode) for mode in (args.thread_type or [None]) for p, pipe in inputs)
    profiles, runs = exercise(build, executable, out, samples, args.codec, args.threads, args.map, args.reference)
    profile = out / "combined.profdata"
    subprocess.run([llvm_tool("llvm-profdata", args.llvm_bin), "merge", "-sparse", *profiles,
                    "-o", profile], check=True)
    export = [llvm_tool("llvm-cov", args.llvm_bin), "export", executable, f"-instr-profile={profile}"]
    data = json.loads(subprocess.check_output(export))
    with (out / "coverage.lcov").open("wb") as lines:
        subprocess.run([*export, "--format=lcov", "--skip-functions"], check=True, stdout=lines)
    rows = []
    for fn in data["data"][0]["functions"]:
        region = fn["regions"][0]
        origin, name = source_name(fn["filenames"][region[5]], build)
        rows.append((origin, name, region[0], fn["name"], fn["count"]))
    rows.sort()
    executed = [row for row in rows if row[-1]]
    for filename, records in (("compiled-functions.tsv", rows), ("executed-functions.tsv", executed)):
        with (out / filename).open("w") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(("origin", "source", "line", "function", "calls"))
            writer.writerows(records)
    summary = {"codec": args.codec, "threads": args.threads, "instrumented_objects": units, "runs": runs,
               "compiled_function_records": len(rows), "executed_function_records": len(executed)}
    if args.reference:
        summary["reference_executable"] = str(args.reference.resolve())
    (out / "run.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"{len(units)} C objects, {len(runs)} matching decodes, {len(executed)} executed function records")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--codec", required=True, choices=("h264", "hevc", "vvc"))
    parser.add_argument("--threads", type=int, default=1, help="decoder threads for both binaries")
    parser.add_argument("--thread-type", action="append", choices=("frame", "slice"),
                        help="exercise each input in this mode (repeat for both)")
    parser.add_argument("--map", default="0:v:0", help="FFmpeg output selection, e.g. 0:view:all for multiview")
    parser.add_argument("--caller-map", type=Path, help="JSON mapping extra FFmpeg caller objects to registered roots")
    parser.add_argument("--build", required=True, type=Path, help="configured directory containing ffmpeg")
    parser.add_argument("--out", required=True, type=Path, help="scratch directory for profiles and receipts")
    parser.add_argument("--reference", type=Path, help="also match every decoded checksum against this FFmpeg executable")
    parser.add_argument("--llvm-bin", type=Path, help="directory containing the compiler's LLVM tools")
    parser.add_argument("--sample", type=Path, action="append", default=[], help="video file to decode")
    parser.add_argument("--pipe", type=Path, action="append", default=[], help="Annex B sample to feed via stdin")
    args = parser.parse_args()
    if not args.sample and not args.pipe:
        parser.error("supply --sample or --pipe")
    audit(args)
