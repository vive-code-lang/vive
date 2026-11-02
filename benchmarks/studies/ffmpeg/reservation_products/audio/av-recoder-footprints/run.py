#!/usr/bin/env python3
"""Rebuild and inspect the five Linux two-worker AV recoder executables."""
import argparse
import fcntl
import json
import os
import platform
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parents[2]
sys.path[:0] = [str(HERE), str(FFMPEG)]
from model import cache_path
from prepare import CALLBACKS, CORE, REPO, REVIEW, ROLES, UPSTREAM, data, stage
from reservation_products.images.download import fetch
from sdk import configuration, options


def original_table(text):
    names = {pin[:7]: role for role, pin in ROLES.items()}
    return {names[pin]: {"file_bytes": int(file.replace(",", "")), "text_bytes": int(text.replace(",", ""))}
            for pin, file, text in re.findall(r'^\| [^|]*`([0-9a-f]{7})` \| ([\d,]+) \| ([\d,]+) \|$', text, re.M)}


def run_logged(command, cwd, log):
    with log.open("w") as output:
        result = subprocess.run(command, cwd=cwd, stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"Command exited {result.returncode}. See {log}")


def build_issuer(cache, role):
    core = cache / "sources" / role / "core"
    binary = core / ".lake/build/bin/nativeC"
    if not binary.exists():
        run_logged(["lake", "build", "nativeC"], core, cache / (role + ".log"))
    return binary


def media(cache, archive, mode, issuer, cc, jobs):
    result = cache / "sdk" / mode
    receipt = cache / ("sdk-" + mode + ".json")
    if mode == "vive" and receipt.is_file():
        compiler = subprocess.check_output([cc, "--version"], text=True).splitlines()[0]
        if json.loads(receipt.read_text())["cc"] != compiler:
            raise ValueError(f"The cached hybrid was issued by a different compiler. Use a separate --cache for {compiler}.")
    if not receipt.is_file():
        command = [sys.executable, HERE / "sdk.py", cache, archive, mode, cc, str(jobs), CALLBACKS]
        if issuer:
            command.extend(["--native-c", issuer])
        run_logged(command, cache, cache / ("sdk-" + mode + ".log"))
    return result


def issue(cache, sdk, issuer, cc, supplied_sdk):
    binaries = {}
    for role in ROLES:
        source = cache / "sources" / role
        output = cache / "products" / role
        binary = output / "vive-ffmpeg"
        trace = output / "compile.json"
        last_link = json.loads(trace.read_text())[-1] if trace.is_file() else {}
        matches = last_link.get("argv", [None])[0] == cc and last_link.get("cwd") == str(sdk.resolve())
        if supplied_sdk or not binary.is_file() or not matches:
            trace.unlink(missing_ok=True)
            output.mkdir(parents=True, exist_ok=True)
            run_logged([sys.executable, HERE / "compile.py", trace, source / "ports/ffmpeg/build.py", "--native-c", issuer,
                        "--parallel-recode", "--ffmpeg-build", sdk, "--cc", cc, "--out", output],
                       source, output / "build.log")
        binaries[role] = binary
    return binaries


def footprint(binary):
    sections = subprocess.check_output(["size", "-A", binary], text=True)
    text = next(int(row.split()[1]) for row in sections.splitlines() if row.split()[:1] == [".text"])
    with binary.open("rb") as f:
        header = f.read(20)
    if header[:6] != b"\x7fELF\x02\x01" or int.from_bytes(header[18:20], "little") != 62:
        raise ValueError(f"Expected an x86-64 Linux ELF: {binary}")
    headers = subprocess.check_output(["readelf", "-SW", binary], text=True)
    if not re.search(r"\]\s+\.symtab\s+SYMTAB\s", headers):
        raise ValueError(f"The historical application footprint requires an unstripped ELF: {binary}")
    return {"file_bytes": binary.stat().st_size, "text_bytes": text}


def qualify(sources, binaries, stock, ffprobe, work):
    sys.path.insert(0, str(sources / "grader/ports/ffmpeg"))
    from recode.av import check as av
    from recode.av.duration import info
    from recode.parallel_check import command as video_command
    from recode.hflip_check import filtered_command
    from remux.check import compare_output, decoded, probe

    work.mkdir(parents=True, exist_ok=True)
    av_input, pcm = av.make_input(stock, work, "video_first_eof", *av.CASES["video_first_eof"])
    video_input = work / "video_first_eof-video.mkv"

    def encode(exe, mode, output):
        if mode.startswith("av-"):
            pipe = mode.endswith("stdout")
            command = av.command(exe, av_input, "pipe:1" if pipe else output)
        else:
            pipe = False
            command = (filtered_command if mode == "hflip" else video_command)(exe, video_input, output, None)
        if pipe:
            with output.open("wb") as stream:
                subprocess.run(command, check=True, stdout=stream)
        else:
            subprocess.run(command, check=True)

    references = {}
    for mode in ("video", "hflip", "av-file", "av-stdout"):
        path = work / ("stock-" + mode + ".mkv")
        encode(stock, mode, path)
        references[mode] = (probe(ffprobe, path), decoded(stock, path, "v", "yuv420p"), info(path))
    results = {}
    for role, binary in binaries.items():
        modes = ["video"]
        if role != "before-flip":
            modes.append("hflip")
        if role in ("two-stream", "duration"):
            modes += ["av-file", "av-stdout"]
        observed = {}
        for mode in modes:
            path = work / (role + "-" + mode + ".mkv")
            encode(binary, mode, path)
            actual = probe(ffprobe, path)
            control, frames, header = references[mode]
            compare_output(role + "/" + mode, actual, control)
            if decoded(stock, path, "v", "yuv420p") != frames:
                raise ValueError(f"Decoded video differs for {role}/{mode}")
            if mode.startswith("av-") and decoded(stock, path, "a", "s16le") != pcm:
                raise ValueError(f"Decoded PCM differs for {role}/{mode}")
            actual_header = info(path)
            if mode == "av-stdout":
                expected = None if role == "two-stream" else header["duration_ticks"]
                if actual_header["duration_ticks"] != expected:
                    raise ValueError(f"Unexpected {role} stdout duration")
            observed[mode] = {"container_bytes": path.stat().st_size, "packets": len(actual["packets"]),
                              "complete_packet_bytes": sum(len(p["data"]) for p in actual["packets"]),
                              "decoded_video_bytes": len(frames), "decoded_pcm_bytes": len(pcm) if mode.startswith("av-") else 0,
                              **actual_header}
        results[role] = observed
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE"))
    parser.add_argument("--archive", type=Path, help="Pinned FFmpeg 8.1.1 source archive")
    parser.add_argument("--sdk", type=Path, help="Existing full image2-fixed hybrid FFmpeg build")
    parser.add_argument("--stock", type=Path, help="Independent FFmpeg 8.1.1 command")
    parser.add_argument("--ffprobe", type=Path, help="Independent FFmpeg 8.1.1 packet observer")
    parser.add_argument("--products", type=Path, help="Inspect five retained ROLE/vive-ffmpeg files")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not (args.history or args.stage_only) and (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        parser.error("Running these original x86-64 Linux command products requires Linux x86-64.")
    if args.history:
        table = data(args.repo, REVIEW, "ports/ffmpeg/recode/av/README.md").decode()
        result = {"mode": "original recorded Linux linked extents", "source_revision": REVIEW,
                  "application_issuer": CORE, "roles": original_table(table)}
    else:
        base = cache_path(args.cache)
        cache = base / "historical/reservation-products/av-recoder-footprints"
        cache.mkdir(parents=True, exist_ok=True)
        with (cache / "build.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            sources = cache / "sources"
            if args.stage_only or not (sources / "sources.json").exists():
                stage(args.repo.resolve(), cache)
            if args.stage_only:
                result = json.loads((sources / "sources.json").read_text())
            else:
                need_sdk = not args.products and not args.sdk
                need_stock = not args.stock or not args.ffprobe
                if need_sdk or need_stock:
                    archive = args.archive or fetch(base / "n8.1.1.tar.gz", f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{UPSTREAM}")
                callback_issuer = build_issuer(cache, "callback-issuer") if need_sdk else None
                sdk = media(cache, archive, "vive", callback_issuer, args.cc, args.jobs) if need_sdk else args.sdk
                stock = media(cache, archive, "stock", callback_issuer, args.cc, args.jobs) if need_stock else None
                original_config = json.loads((sources / "historical-config.json").read_text())["ffmpeg_config"]
                configurations = {}
                if sdk:
                    configurations["hybrid"] = configuration(sdk)
                    if options(configurations["hybrid"]["FFMPEG_CONFIGURATION"]) != options(original_config["hybrid"]["FFMPEG_CONFIGURATION"]):
                        raise ValueError("The hybrid SDK must use the full set of recorded FFmpeg configure options.")
                reference = args.stock or stock / "ffmpeg"
                if (reference.parent / "ffbuild/config.mak").is_file():
                    configurations["stock"] = configuration(reference.parent)
                binaries = ({name: args.products / name / "vive-ffmpeg" for name in ROLES} if args.products else
                            issue(cache, sdk, build_issuer(cache, "app-issuer"), args.cc, args.sdk is not None))
                extents = {role: footprint(binary) for role, binary in binaries.items()}
                grading = qualify(sources, binaries, args.stock or stock / "ffmpeg",
                                  args.ffprobe or stock / "ffprobe", cache / "qualification")
                result = {"mode": "supplied ELF products" if args.products else "source-built ELF products",
                          "source_revision": REVIEW, "application_issuer": CORE, "source_roles": ROLES,
                          "ffmpeg_configurations": configurations, "original_configurations": original_config,
                          "extents": extents, "archived_extents": original_table((sources / "original-table.md").read_text()),
                          "graded_complete_outputs": grading}
                if not args.products:
                    result["cc"] = subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]
                    result["application_compile_traces"] = {role: str((binary.parent / "compile.json").relative_to(cache))
                                                           for role, binary in binaries.items()}
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        sys.stdout.write(encoded)


if __name__ == "__main__":
    main()
