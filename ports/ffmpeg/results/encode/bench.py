"""Compare complete single-threaded native MPEG-4 encoding commands and their media outputs."""
import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
from fractions import Fraction
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import random
import subprocess
import sys
import tempfile
import time

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT / "authoring/transcode"))
import bench as base
sys.path.insert(0, str(PORT / "remux"))
import check as mux

MEDIA = base.CACHE / "vive-media-img2dec-close-builtin"
LIBRARY = "0316e1041591dc4266f245edd2f4c2fdbb62d839"
FIRST_C = "a01d94d9d766c55cda64d548fb5f11acea07612d"
COMPILER = LIBRARY
CASES = {"short": (48, 32, 9, 24, 1), "medium": (320, 192, 96, 24000, 1001),
         "large": (640, 360, 72, 25, 1)}
SEED = 20261029


def make_input(path, case):
    w, h, n, num, den = case
    planes = []
    for c, (width, height) in enumerate(((w, h), (w//2, h//2), (w//2, h//2))):
        texture = [bytes(16 + (x * (5+c) + y * (7-c) + 11 * ((x//16) ^ (y//16)) +
                              (x % 17) * (y % 13) + 61*c) % 220 for x in range(width + 64))
                   for y in range(height + 16)]
        planes.append((width, height, texture))
    with path.open("wb") as file:
        file.write(f"YUV4MPEG2 W{w} H{h} F{num}:{den} Ip A1:1 C420jpeg\n".encode())
        for frame in range(n):
            file.write(b"FRAME\n")
            for c, (width, height, texture) in enumerate(planes):
                x, y = (frame * (c+2)) % 64, (frame * (c+1)) % 16
                for row in texture[y:y+height]:
                    file.write(row[x:x+width])


def command(exe, arm, source):
    return [exe, "-hide_banner", "-nostdin", "-v", "error", "-f", "yuv4mpegpipe", "-i", source,
            "-an", "-c:v", "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3", "-threads:v", "1",
            "-f", "matroska", "pipe:1" if arm == "stock" else "-"]


def encode(exe, arm, source, path):
    # The AVIO protocol stays a nonseekable pipe even when its fd captures to a file.
    with path.open("wb") as out:
        subprocess.run(command(exe, arm, source), stdin=subprocess.DEVNULL, stdout=out, check=True)


def examine(stock, matroska, case):
    width, height, count, num, den = case
    probe = stock.with_name("ffprobe")
    raw = mux.probe(probe, matroska, nofill=True)
    stream, = raw["streams"]
    assert (stream["codec_name"], stream["pix_fmt"], stream["width"], stream["height"]) == ("mpeg4", "yuv420p", width, height)
    packets = raw["packets"]
    assert len(packets) == count
    details = json.loads(base.checked([probe, "-v", "error", "-threads", "1", "-select_streams", "v:0",
                          "-show_entries", "stream=sample_aspect_ratio,field_order,color_range,color_space,chroma_location,"
                          "r_frame_rate,avg_frame_rate,has_b_frames:packet=pts,dts,duration,flags:"
                          "frame=best_effort_timestamp,pict_type", "-of", "json", matroska]))
    events = details["packets_and_frames"]
    clocks = [e for e in events if e["type"] == "packet"]
    display = [e for e in events if e["type"] == "frame"]
    assert len(display) == len(clocks) == count and details["streams"][0]["has_b_frames"] > 0
    pts = [e["pts"] for e in clocks]
    assert any(a > b for a, b in zip(pts, pts[1:])), "packet presentation timestamps stayed in display order"
    assert [e["best_effort_timestamp"] for e in display] == sorted(pts)
    tb = Fraction(stream["time_base"])
    assert all(abs((e["best_effort_timestamp"] - min(pts)) * tb - Fraction(i * den, num)) <= tb
               for i, e in enumerate(display)), "display timestamps differ from input's rational frame cadence"
    types = Counter(e["pict_type"] for e in display)
    assert types["B"] > 0 and types["I"] > 0
    decoded = base.checked([stock, "-v", "error", "-xerror", "-threads", "1", "-i", matroska, "-map", "0:v:0",
                            "-pix_fmt", "yuv420p", "-fps_mode", "passthrough", "-threads", "1", "-f", "rawvideo", "pipe:1"])
    assert len(decoded) == width * height * 3 // 2 * count
    def clock(p):
        return [p.get("pts"), p.get("dts"), p.get("duration"), p["flags"]]
    payloads = [p["data"] for p in packets]
    extra = mux.dump_bytes(stream.pop("extradata", ""))
    facts = {"stream": {**stream, **details["streams"][0]}, "codec_extradata_bytes": len(extra), "frames": count,
             "picture_types": dict(types), "picture_types_in_display_order": "".join(e["pict_type"] for e in display),
             "display_pts": sorted(pts), "decoded_yuv_bytes": len(decoded),
             "packet_payload_bytes": sum(map(len, payloads)), "packet_sizes": list(map(len, payloads)),
             "packet_clock_fields": ["pts", "dts", "duration", "flags"],
             "packet_clocks_no_fill": [clock(p) for p in packets], "packet_clocks_default": [clock(p) for p in clocks]}
    return facts, extra, payloads, decoded


def qualify(programs, fixtures, cache, revision):
    cache.mkdir(parents=True, exist_ok=True)
    result = {}
    for name, case in CASES.items():
        source = fixtures / (name + ".y4m")
        observation, container_sizes = {}, {}
        for arm, exe in programs.items():
            capture = cache / f"{name}-{arm}.mkv"
            encode(exe, arm, source, capture)
            observation[arm] = examine(programs["stock"], capture, case)
            container_sizes[arm] = capture.stat().st_size
        baseline = observation["stock"]
        for arm, candidate in observation.items():
            if arm == "stock":
                continue
            base.compare_bytes(f"{name}/{arm}/codec extradata", candidate[1], baseline[1])
            assert len(candidate[2]) == len(baseline[2])
            for i, (actual, expected) in enumerate(zip(candidate[2], baseline[2])):
                base.compare_bytes(f"{name}/{arm}/packet-{i}", actual, expected)
            base.compare_bytes(f"{name}/{arm}/decoded YUV420P", candidate[3], baseline[3])
            for key in baseline[0]:
                mux.same(f"{name}/{arm}/{key}", candidate[0][key], baseline[0][key])
        reference = (cache / f"{name}-stock.mkv").read_bytes()
        differences = {}
        for arm in programs:
            if arm == "stock":
                continue
            actual = (cache / f"{name}-{arm}.mkv").read_bytes()
            if actual != reference:
                differences[arm] = next((i for i, (a, b) in enumerate(zip(actual, reference)) if a != b),
                                        min(len(actual), len(reference)))
            else:
                differences[arm] = None
        result[name] = {"input_wh_frames_rate": list(case), "y4m_bytes": source.stat().st_size, "capture_bytes": container_sizes,
                        "first_container_byte_difference_from_stock": differences,
                        **baseline[0]}
    report = {"app_revision": revision, "arms": sorted(programs), "fixtures": result}
    (cache / "qualification.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def measure(programs, fixtures):
    rng, times = random.Random(SEED), []
    commands = {(name, arm): command(exe, arm, fixtures / (name + ".y4m"))
                for name in CASES for arm, exe in programs.items()}
    def execute(args):
        p = subprocess.run(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        if p.returncode:
            raise RuntimeError(f"{args}: {p.stderr.decode(errors='replace')}")
    for args in commands.values():
        execute(args)
    unique = list(permutations(programs))
    orders = {name: unique * (24 // len(unique)) for name in CASES}
    for schedule in orders.values():
        rng.shuffle(schedule)
    for block in range(24):
        names = list(CASES)
        rng.shuffle(names)
        for name in names:
            for pos, arm in enumerate(orders[name][block], 1):
                start = time.perf_counter_ns()
                execute(commands[name, arm])
                elapsed = time.perf_counter_ns() - start
                times.append({"block": block + 1, "workload": name, "position": pos, "arm": arm, "wall_ns": elapsed})
    return times


def summarize(rows, programs):
    result = {}
    for name in CASES:
        blocks = [{r["arm"]: r["wall_ns"] for r in rows if r["workload"] == name and r["block"] == n}
                  for n in range(1, 25)]
        pairs = [("vive", "stock")]
        if "c" in programs:
            pairs += [("vive", "c"), ("c", "stock")]
        result[name] = {"wall_ms": {arm: base.five([p[arm] / 1e6 for p in blocks]) for arm in programs},
                        "paired_ratios": {a + "/" + b: base.five([p[a] / p[b] for p in blocks]) for a, b in pairs}}
    return result


def describe(programs, release, library, library_revision):
    label = lambda path: str(path).replace(str(base.ROOT) + "/", "")
    hybrid = base.checked([library / "ffprobe", "-version"]).decode().splitlines()
    assert "--enable-libvive-" in hybrid[2]
    images = {}
    for arm, exe in programs.items():
        symbols = set(base.checked(["nm", "-gj", exe]).decode().splitlines())
        expected = {"_avcodec_send_frame", "_avcodec_receive_packet", "_ff_mpeg4_encoder"}
        if arm != "stock":
            expected.add("_vive_encode_mpeg4")
        relevant = symbols & (expected | {"_vive_encode_mpeg4"})
        assert relevant == expected
        images[arm] = {"path": label(exe), "bytes": exe.stat().st_size, "sampled_symbols": sorted(relevant),
                       "dynamic_libraries": [s.strip().split(" (")[0] for s in
                                             base.checked(["otool", "-L", exe]).decode().splitlines()[1:]]}
    return {"checked_app_revision": release, "ffmpeg_library_release": library_revision, "ffmpeg_revision": base.REVISION,
            "host": {"platform": platform.platform(), "cpu":base.checked(["sysctl", "-n", "machdep.cpu.brand_string"]).decode().strip(),
                     "python": platform.python_version()}, "stock_version": base.verify_reference(programs["stock"]),
            "hybrid_version": [s.replace(str(base.ROOT), "$VIVE_ROOT") for s in hybrid], "executables": images,
            "commands": {a: [str(x) for x in command(a, a, "INPUT")] for a in programs}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, default=MEDIA / "stock/ffmpeg")
    p.add_argument("--vive", type=Path)
    p.add_argument("--c", type=Path, help="independently qualified native scheduler using the same host and archives")
    p.add_argument("--c-revision", help="exact revision of the C source that produced the measured executable")
    p.add_argument("--c-source", type=Path, help="tracked C source actually used in the matched build")
    p.add_argument("--c-grade", type=Path, help="independent grader's JSON for the exact pair (defaults to repair-grade/grade.json)")
    p.add_argument("--revision")
    p.add_argument("--library", type=Path, default=MEDIA / "vive")
    p.add_argument("--library-revision", default=LIBRARY)
    p.add_argument("--library-report", type=Path, help="paired FFmpeg build receipt to retain native patch provenance")
    p.add_argument("--compiler-revision", default=COMPILER)
    p.add_argument("--fixtures", type=Path, default=base.CACHE / "encode-bench-fixtures")
    p.add_argument("--cache", type=Path, default=base.CACHE / "encode-bench-captures")
    p.add_argument("--prepare-fixtures", action="store_true")
    p.add_argument("--measure", type=Path, metavar="RESULT_JSON", help="time the previously qualified pair, raw TSV beside JSON")
    args = p.parse_args()
    programs = {"stock": args.stock.resolve()}
    if args.vive:
        programs["vive"] = args.vive.resolve()
    if args.c:
        if not (args.vive and args.c_revision and args.c_source):
            p.error("--c requires --vive, --c-revision and --c-source")
        programs["c"] = args.c.resolve()
    if args.prepare_fixtures:
        args.fixtures.mkdir(parents=True, exist_ok=True)
        for name, case in CASES.items():
            make_input(args.fixtures / (name + ".y4m"), case)
    if args.measure is None:
        report = qualify(programs, args.fixtures, args.cache, args.revision)
        for name, entry in report["fixtures"].items():
            print(name, entry["frames"], "frames:", entry["picture_types"], entry["packet_payload_bytes"], "payload bytes")
        return
    if not args.vive or not args.revision:
        p.error("--measure requires --vive and --revision")
    grade = json.loads((args.cache / "qualification.json").read_text())
    assert grade["app_revision"] == args.revision and grade["arms"] == sorted(programs)
    # Streaming Matroska may assign fresh UIDs or muxer metadata. Recheck the media
    # rather than comparing complete container binaries.
    with tempfile.TemporaryDirectory() as tmp:
        fresh = qualify(programs, args.fixtures, Path(tmp), args.revision)
        for name, stable in grade["fixtures"].items():
            variable = {"capture_bytes", "first_container_byte_difference_from_stock"}
            one = {k:v for k,v in fresh["fixtures"][name].items() if k not in variable}
            assert one == {k:v for k,v in stable.items() if k not in variable}
    report = {**describe(programs, args.revision, args.library.resolve(), args.library_revision), "qualification": grade}
    report["core_compiler_revision"] = args.compiler_revision
    if args.library_report:
        library = json.loads(args.library_report.read_text())
        assert library["ffmpeg_revision"] == base.REVISION and library["vive_revision"] == args.library_revision
        assert library["builds"]["stock"]["ffmpeg_bytes"] == programs["stock"].stat().st_size
        assert library["builds"]["vive"]["ffmpeg_bytes"] == (args.library / "ffmpeg").stat().st_size
        report["ffmpeg_build_report"] = str(args.library_report.resolve().relative_to(base.ROOT))
        report["native_ffmpeg_patches"] = {arm: library["builds"][arm]["upstream_fixes"] for arm in ("stock", "vive")}
        shared = {}
        for name in ("mpeg4videoenc.o", "mpegvideo_enc.o", "motion_est.o"):
            stock_object = (programs["stock"].parent / "libavcodec" / name).read_bytes()
            hybrid_object = (args.library / "libavcodec" / name).read_bytes()
            shared[name] = {"bytes": len(stock_object), "stock_equals_hybrid": stock_object == hybrid_object}
        report["native_encoder_objects"] = shared
    if args.c:
        path = args.c_source.resolve().relative_to(base.ROOT)
        admission_path = args.c_grade or programs["c"].parents[2] / "repair-grade/grade.json"
        admission = json.loads(admission_path.read_text())
        assert (admission["source_revision"], admission["candidate_revision"], admission["compiler_revision"]) == (
            args.revision, args.c_revision, args.compiler_revision)
        for mode in ("ordinary", "asan_ubsan"):
            suite = admission["grades"][mode]
            assert all(suite[arm]["status"] == "passed" for arm in ("vive", "c"))
            assert suite["compared_oracle_reports"]["differences"] == 0
        actual = base.checked(["git", "-C", base.ROOT, "show", f"{args.c_revision}:{path}"])
        first_path = "ports/ffmpeg/authoring/encode/first.c"
        first = base.checked(["git", "-C", base.ROOT, "show", f"{FIRST_C}:{first_path}"])
        base.compare_bytes("measured C source revision", actual, args.c_source.read_bytes())
        report["independent_c"] = {"initial_submission_revision": FIRST_C, "initial_path": first_path,
                                   "measured_revision": args.c_revision, "measured_path": str(path),
                                   "measured_source_equals_first_submission": first == actual,
                                   "admission": str(admission_path.resolve().relative_to(base.ROOT)),
                                   "oracle_revision": admission["checker_revision"],
                                   "ordinary_and_asan_ubsan_matched_fields": True}
        aliases = programs["c"].parents[2] / "aliases/status.json"
        if aliases.exists():
            records = json.loads(aliases.read_text())
            for modes in records.values():
                assert all(modes[a]["exit"] == 0 and not modes[a]["sanitizer_reports"] for a in ("vive", "c"))
                assert modes["vive"]["cases"] == modes["c"]["cases"]
            report["independent_c"]["alias_cases_per_arm"] = {m: v["vive"]["cases"] for m, v in records.items()}
        build_path = programs["c"].parent.parent / "build.json"
        build = json.loads(build_path.read_text())
        assert build["compiler_argv_lists_identical"] and build["scheduler_objects_differ"] and not build["differing_shared_files"]
        canonical = base.CACHE / "releases" / args.revision / "public/vive-ffmpeg"
        base.compare_bytes("paired/canonical checked executable", programs["vive"].read_bytes(), canonical.read_bytes())
        report["paired_build"] = {"checked_executable_equals_canonical_release": True,
                                  "build_report": str(build_path.relative_to(base.ROOT)),
                                  "identical_cc_invocations": build["compiler_invocations_per_variant"],
                                  "identical_shared_generated_sources": len(build["shared_generated_sources"]),
                                  "identical_shared_objects": len(build["shared_objects"]),
                                  "identical_shared_archives": len(build["shared_archives"]),
                                  "scheduler_optimization_flags": build["scheduler_compile_flags"]}
    report["loadavg_start"] = os.getloadavg()
    report["started_utc"] = datetime.now(timezone.utc).isoformat()
    rows = measure(programs, args.fixtures)
    report["ended_utc"] = datetime.now(timezone.utc).isoformat()
    report["loadavg_end"] = os.getloadavg()
    report["design"] = {"observations": len(rows), "blocks_per_workload":24,
                        "order": "each arm permutation equally often; shuffle workloads within each block",
                        "seed":SEED, "clock":"perf_counter_ns immediately before spawning through exit",
                        "warmup":"one full untimed run per app and workload", "sink":"nonseekable AVIO stdout to /dev/null",
                        "quantiles":"inclusive quartiles; paired ratios within block"}
    report["summary"] = summarize(rows, programs)
    raw = args.measure.with_suffix(".tsv")
    report["raw_rows"] = raw.name
    args.measure.parent.mkdir(parents=True, exist_ok=True)
    with raw.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    args.measure.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
