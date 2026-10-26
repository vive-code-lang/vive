"""Benchmark complete native MPEG-4/B-picture Matroska recoding commands."""
import argparse
import csv
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from encode.check import arguments
from recode.stock_check import trace
from reference import CACHE, RELEASE, REVISION, ROOT
from remux.check import good, same
from results.encode.bench import CASES, examine, make_input, summarize

SEED = 20261026
BLOCKS = 24


def mv_payload(ffmpeg, path):
    return good([ffmpeg, "-v", "error", "-i", path, "-map", "0:v:0", "-c", "copy",
                 "-f", "data", "pipe:1"]).stdout


def prepare(stock, fixtures):
    fixtures.mkdir(parents=True, exist_ok=True)
    report = {}
    with tempfile.TemporaryDirectory(dir=fixtures) as tmp:
        for name, case in CASES.items():
            y4m, source = fixtures/f"{name}.y4m", fixtures/f"{name}.mkv"
            center = Path(tmp)/"center.mkv"
            make_input(y4m, case)
            good([stock, "-y", "-v", "error", *arguments(y4m, center, threads=1)])
            # MPEG-4 decodes as left-sited. Give the same textured Y/U/V
            # samples that siting in the Y4M header and Matroska stream.
            header, body = y4m.read_bytes().split(b"\n", 1)
            assert header.endswith(b" C420jpeg"), header
            y4m.write_bytes(header.removesuffix(b"C420jpeg") + b"C420mpeg2\n" + body)
            good([stock, "-y", "-v", "error", *arguments(y4m, source, threads=1)])
            original = mv_payload(stock, center)
            same(f"{name} earlier fixture's MPEG-4 payload bytes", mv_payload(stock,source), original)
            report[name] = dict(width_height_frames_fps_num_den=case, authored_y4m_bytes=y4m.stat().st_size,
                                input_matroska_bytes=source.stat().st_size, compressed_bytes=len(original),
                                earlier_chroma="center", input_chroma="left", identical_mpeg4_payload=True)
    (fixtures/"fixtures.json").write_text(json.dumps(report, indent=2) + "\n")


def command(exe, source, debug=False):
    log = ["-v", "verbose", "-nostats", "-debug_ts"] if debug else ["-v", "error"]
    return [exe, *log, "-y", "-threads:v", "1", "-f", "matroska", "-i", source, "-map", "0:v:0",
            "-an", "-c:v", "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3", "-threads:v", "1",
            "-f", "matroska", "-"]


def execute(args, env, output=subprocess.DEVNULL):
    result = subprocess.run(args, stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.PIPE, env=env)
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors="replace"))
    return result.stderr


def hook_clocks(stderr):
    received, written, inputs, decoded, delayed = [], [], [], [], []
    draining = False
    for line in stderr.decode().splitlines():
        f = line.split()
        if f[:3] == ["VIVE_TRANSCODE", "flush", "ok"]:
            draining = True
        elif f[:2] == ["VIVE_RECODE_FRAME", "decode"]:
            decoded.append(int(f[3]))
            if draining:
                delayed.append(int(f[3]))
        elif f[:2] == ["VIVE_RECODE_FRAME", "send"] and int(f[7]) == 0:
            inputs.append([int(f[4]), f"{f[5]}/{f[6]}"])
        elif f[:2] == ["VIVE_ENCODE_TS", "receive"]:
            received.append(list(map(int, f[2:])))
        elif f[:2] == ["VIVE_ENCODE_TS", "write"]:
            written.append(list(map(int, f[2:6])))
    return inputs, received, written, decoded, delayed


def qualify(stock, vive, hooks, fixtures, captures, env, *, match_decoder_drain=True):
    captures.mkdir(parents=True, exist_ok=True)
    prepared = json.loads((fixtures/"fixtures.json").read_bytes())
    trace_env = dict(env, VIVE_RECODE_TRACE="1", VIVE_ENCODE_TRACE="1", VIVE_TRANSCODE_TRACE="1")
    results = {}
    for name, case in CASES.items():
        src = fixtures/f"{name}.mkv"
        same("fixture shape", prepared[name]["width_height_frames_fps_num_den"], list(case))
        src_facts = examine(stock, src, case)[0]
        same("source pixels and stream chroma siting", src_facts["stream"]["chroma_location"], "left")
        outputs = {arm: captures/f"{name}-{arm}.mkv" for arm in ("stock", "vive", "hooks")}
        with outputs["stock"].open("wb") as out:
            stock_trace = trace(execute(command(stock, src, debug=True), env, out))
        with outputs["vive"].open("wb") as out:
            public_log = execute(command(vive, src), trace_env, out)
            assert all(tag not in public_log for tag in (b"VIVE_RECODE_FRAME", b"VIVE_ENCODE_TS", b"VIVE_TRANSCODE", b"VIVE_PARALLEL"))
        with outputs["hooks"].open("wb") as out:
            hook_log = execute(command(hooks, src), trace_env, out)
        (captures/f"{name}-hooks.log").write_bytes(hook_log)
        ref = examine(stock, outputs["stock"], case)
        app = examine(stock, outputs["vive"], case)
        same(f"{name} public stream, clocks and pictures", app[0], ref[0])
        same(f"{name} public codec extradata", app[1], ref[1])
        for i, (actual, expected) in enumerate(zip(app[2],ref[2],strict=True)):
            same(f"{name} public compressed packet {i}", actual, expected)
        same(f"{name} public decoded YUV", app[3], ref[3])
        same(f"{name} diagnostic packet payloads", mv_payload(stock,outputs["hooks"]), b"".join(ref[2]))
        inputs, received, written, decoded, delayed = hook_clocks(hook_log)
        expected_receive = [[*r[:3], sz]
                            for r, sz in zip(stock_trace["enc_out"], ref[0]["packet_sizes"], strict=True)]
        same(f"{name} encoder input PTS and clock", inputs, stock_trace["enc_in"])
        same(f"{name} encoder clocks and sizes", [r[:4] for r in received], expected_receive)
        same(f"{name} pre-mux clocks and sizes", written, stock_trace["mux"])
        same(f"{name} decoded input PTS", decoded, [d[0] for d in stock_trace["dec"]])
        if match_decoder_drain:
            same(f"{name} delayed decoded input PTS", delayed, [d[0] for d in stock_trace["dec"] if d[-1]=="drain"])
            assert delayed
        same(f"{name} full decoded-frame count", len(decoded), case[2])
        assert any(r[-1] for r in received)
        results[name] = dict(fixture=prepared[name], source=src_facts, output=ref[0],
                             codec_extradata_packets_and_decoded_planes_equal=True,
                             matroska_bytes={arm:p.stat().st_size for arm,p in outputs.items()},
                             compressed_payload_bytes=sum(map(len,ref[2])), decoded_plane_bytes=len(ref[3]),
                             decoder_drain_pts=delayed, vive_encoder_drain_pts=[r[0] for r in received if r[-1]],
                             stock_encoder_drain_pts=[r[0] for r in stock_trace["enc_out"] if r[-1]=="drain"],
                             premux_fields=["pts","dts","duration","bytes"], premux_packets=written,
                             encoder_fields=["pts","dts","duration","bytes","vive_drain"], encoder_packets=received)
    return results


def measure(stock, vive, fixtures, env):
    rng = random.Random(SEED)
    cmds = {(name, arm): command(exe, fixtures/f"{name}.mkv")
            for name in CASES for arm,exe in (("stock",stock),("vive",vive))}
    for _ in range(2):
        warm = list(cmds.values())
        rng.shuffle(warm)
        for cmd in warm:
            execute(cmd,env)
    schedule = {name: [("stock","vive"),("vive","stock")]*(BLOCKS//2) for name in CASES}
    for orders in schedule.values():
        rng.shuffle(orders)
    rows = []
    for block in range(BLOCKS):
        workloads = list(CASES)
        rng.shuffle(workloads)
        for name in workloads:
            for position, arm in enumerate(schedule[name][block], 1):
                start = time.perf_counter_ns()
                execute(cmds[name,arm],env)
                rows.append(dict(block=block+1, workload=name, position=position, arm=arm,
                                 wall_ns=time.perf_counter_ns()-start))
    return rows


def paired_summary(rows):
    result = summarize(rows, ("stock","vive"))
    rng = random.Random(SEED+1)
    for name in CASES:
        groups = {"stock-first":[], "vive-first":[]}
        samples = {key:[] for key in ("stock_ms", "vive_ms", "vive/stock")}
        for b in range(1,BLOCKS+1):
            pair = [r for r in rows if r["workload"]==name and r["block"]==b]
            times = {r["arm"]:r["wall_ns"] for r in pair}
            ratio = times["vive"]/times["stock"]
            groups[pair[0]["arm"]+"-first"].append(ratio)
            for arm in ("stock", "vive"):
                samples[arm+"_ms"].append(times[arm]/1e6)
            samples["vive/stock"].append(ratio)
        assert all(len(v)==BLOCKS//2 for v in groups.values())
        draws = [statistics.median([x for group in groups.values() for x in rng.choices(group,k=len(group))])
                 for _ in range(10000)]
        # 2.5% and 97.5%, interpolated between adjacent order statistics.
        cuts = statistics.quantiles(draws,n=40,method="inclusive")
        result[name]["paired_median_bootstrap_95pct"] = [cuts[0], cuts[-1]]
        result[name]["paired_median_by_order"] = {k:statistics.median(v) for k,v in groups.items()}
        outliers = {}
        for key, values in samples.items():
            q1, _, q3 = statistics.quantiles(values,n=4,method="inclusive")
            distance = 1.5*(q3-q1)
            outliers[key] = [[i,value] for i,value in enumerate(values,1)
                             if value<q1-distance or value>q3+distance]
        result[name]["tukey_outliers_block_value"] = outliers
        result[name]["paired_ratio_range"] = [min(samples["vive/stock"]),max(samples["vive/stock"])]
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True, help="stock ffmpeg, with matching ffprobe beside it")
    p.add_argument("--fixtures", type=Path, default=CACHE/"recode-bench/fixtures")
    p.add_argument("--prepare", action="store_true")
    p.add_argument("--vive", type=Path, help="full public Vive binary")
    p.add_argument("--hooks", type=Path, help="diagnostic build from the same source and FFmpeg libraries")
    p.add_argument("--revision", help="exact public application source revision")
    p.add_argument("--compiler-revision", help="exact Core source revision used to compile the public app")
    p.add_argument("--library-revision", help="Vive source revision of the linked patched FFmpeg build")
    p.add_argument("--library-build", type=Path, help="paired FFmpeg build linked by the public and diagnostic executables")
    p.add_argument("--library-patch-revision", help="additional Vive revision supplying a patch to the paired FFmpeg build")
    p.add_argument("--captures", type=Path, default=CACHE/"recode-bench/captures")
    p.add_argument("--qualify", type=Path, help="write functional qualification JSON without timing")
    p.add_argument("--measure", type=Path, help="qualify again, then write timed JSON and raw TSV")
    a = p.parse_args()
    stock = a.stock.resolve()
    banners = {n: good([stock.with_name(n), "-version"]).stdout.decode().splitlines()[:3]
               for n in ("ffmpeg","ffprobe")}
    assert all(f"version {RELEASE} " in lines[0] for lines in banners.values()), banners
    if a.prepare:
        prepare(stock, a.fixtures)
    if not (a.qualify or a.measure):
        return
    if not (a.vive and a.hooks):
        p.error("qualification requires --vive and --hooks")
    if a.measure and not all((a.revision, a.compiler_revision, a.library_revision)):
        p.error("timing requires all three release revisions")
    if a.measure and not a.library_build:
        p.error("timing requires --library-build")
    env = {k:v for k,v in os.environ.items() if not k.startswith(("VIVE_RECODE_","VIVE_ENCODE_","VIVE_TRANSCODE_"))}
    results = qualify(stock,a.vive.resolve(),a.hooks.resolve(),a.fixtures,a.captures,env)
    facts = dict(ffmpeg_reference_pin=REVISION, public_revision=a.revision, core_revision=a.compiler_revision,
                 library_revision=a.library_revision, library_patch_revision=a.library_patch_revision,
                 fixtures=results)
    if a.qualify:
        a.qualify.parent.mkdir(parents=True,exist_ok=True)
        a.qualify.write_text(json.dumps(facts,indent=2)+"\n")
    if not a.measure:
        return
    cpu = (good(["sysctl","-n","machdep.cpu.brand_string"]).stdout.decode().strip()
           if sys.platform=="darwin" else platform.processor())
    def utc():
        return datetime.now(timezone.utc).isoformat()
    def label(path, role):
        path = path.resolve()
        return "$VIVE_ROOT/"+str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else "$"+role
    hybrid_version = good([a.library_build/"ffprobe", "-version"]).stdout.decode().splitlines()[:3]
    assert f"version {RELEASE} " in hybrid_version[0]
    # Compare the native MPEG-4 objects in the two linked FFmpeg builds.
    objects = ["mpeg4videoenc.o", "mpeg4videodec.o", "mpegvideo_enc.o", "motion_est.o"]
    stock_avcodec, hybrid_avcodec = stock.parent/"libavcodec", a.library_build/"libavcodec"
    object_matches = {name:(stock_avcodec/name).read_bytes()==(hybrid_avcodec/name).read_bytes() for name in objects}
    facts.update(host=dict(platform=platform.platform(),cpu=cpu,python=platform.python_version(),
                           logical_cpus=os.cpu_count(),placement="operating-system default, no affinity requested"),
                 stock_build=banners, hybrid_build=[s.replace(str(ROOT),"$VIVE_ROOT").replace(str(a.library_build.resolve()),"$LIBRARY_BUILD") for s in hybrid_version],
                 native_codec_objects_identical=object_matches,
                 executable_paths={k:label(v,k.upper()) for k,v in (("stock",stock),("vive",a.vive),("diagnostic",a.hooks))},
                 binaries_bytes={k:v.stat().st_size for k,v in
                                                      (("stock",stock),("vive",a.vive),("diagnostic",a.hooks))},
                 normalized_commands={k:[str(x) for x in command(k,"INPUT.mkv")] for k in ("stock","vive")},
                 seed=SEED, blocks_per_workload=BLOCKS, samples_per_arm=BLOCKS,
                 warmup="Two untimed complete runs per arm per workload before the timed blocks.",
                 sink="Both commands open nonseekable Matroska stdout, inherited onto the null device.",
                 statistics="Median of paired Vive/stock ratios. Inclusive quartiles. Equal-tailed percentile interval from 10,000 resamples of complete pairs within each arm-order group, seed+1.",
                 interval_start_utc=utc(), load_start=os.getloadavg())
    rows=measure(stock,a.vive.resolve(),a.fixtures,env)
    facts.update(interval_end_utc=utc(), load_end=os.getloadavg(), summary=paired_summary(rows))
    a.measure.parent.mkdir(parents=True,exist_ok=True)
    raw=a.measure.with_suffix(".tsv")
    with raw.open("w",newline="") as file:
        writer=csv.DictWriter(file,fieldnames=rows[0],delimiter="\t",lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    facts["raw_observations"]=raw.name
    a.measure.write_text(json.dumps(facts,indent=2)+"\n")


if __name__ == "__main__":
    main()
