"""Measure elapsed and child CPU time for the complete MPEG-4 command and its two legs."""
import argparse
import csv
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import random
import resource
import statistics
import subprocess
import sys
import time

PORT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(PORT))
from recode.stock_check import planes
from results.recode.bench import CASES, command as recode, mv_payload

ROOT = PORT.parents[1]
OFFICIAL = PORT / "results/recode/bench-runs/a096baa/bench.json"
WORK = ROOT / ".research-cache/ffmpeg/recode-bench"
FIXTURES = WORK / "regenerated-fixtures"
SEED, BLOCKS = 20261031, 12


def paths(receipt):
    return {k: Path(receipt["executable_paths"][k].replace("$VIVE_ROOT", str(ROOT)))
            for k in ("stock", "vive")}


def commands(exe, name, src, decoded):
    # Let both standalone decode commands autodetect the Matroska input.
    # Vive's rawvideo path directly writes planes and pins its decoder to one thread.
    dec = [exe, "-v", "error", "-y", "-threads", "1", "-i", src, "-map", "0:v:0",
           "-pix_fmt", "yuv420p"]
    if name == "stock":
        dec += ["-fps_mode", "passthrough", "-c:v", "rawvideo", "-threads", "1"]
    enc = [exe, "-v", "error", "-y", "-f", "yuv4mpegpipe", "-i", decoded, "-an", "-c:v",
           "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3", "-threads:v", "1", "-f", "matroska", "-"]
    return {"full": recode(exe, src), "decode": dec + ["-f", "rawvideo", "-"], "encode": enc}


def execute(cmd, env, out):
    p = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.PIPE, env=env)
    if p.returncode:
        raise RuntimeError(p.stderr.decode(errors="replace"))
    return p.stdout


def clocks(stock, path):
    return json.loads(subprocess.check_output([stock.with_name("ffprobe"), "-v", "error",
        "-show_entries", "stream=codec_name,width,height,pix_fmt,chroma_location,color_range,avg_frame_rate,time_base,sample_aspect_ratio:packet=pts,dts,duration,size,flags",
        "-of", "json", path]))


def qualify(programs, fixtures, scratch, env, receipt):
    scratch.mkdir(parents=True, exist_ok=True)
    jobs, evidence = {}, {}
    for name, (w, h, n, num, den) in CASES.items():
        source, decoded = fixtures / (name+".mkv"), scratch / (name+".decoded.y4m")
        raw = planes(programs["stock"], source)
        frame_size = w*h*3//2
        assert len(raw) == n*frame_size
        with decoded.open("wb") as output:
            output.write(f"YUV4MPEG2 W{w} H{h} F{num}:{den} Ip A1:1 C420mpeg2 XCOLORRANGE=LIMITED\n".encode())
            for i in range(n):
                output.write(b"FRAME\n")
                output.write(raw[i*frame_size:(i+1)*frame_size])
        outputs = {}
        for arm, exe in programs.items():
            cmds = commands(exe, arm, source, decoded)
            jobs.update({(name, leg, arm):cmd for leg, cmd in cmds.items()})
            assert execute(cmds["decode"], env, subprocess.PIPE) == raw, (name, arm, "decoded planes")
            for leg in ("full", "encode"):
                target = scratch / f"{name}-{leg}-{arm}.mkv"
                with target.open("wb") as out:
                    execute(cmds[leg], env, out)
                outputs[arm,leg] = target
        ref = outputs["stock","full"]
        packets = mv_payload(programs["stock"], ref)
        timing = clocks(programs["stock"], ref)
        assert len(packets) == receipt["fixtures"][name]["compressed_payload_bytes"]
        assert len(timing["packets"]) == n
        for target in outputs.values():
            assert clocks(programs["stock"], target) == timing, (name, target.name, "stream and packet clocks")
            assert mv_payload(programs["stock"], target) == packets, (name, target.name, "compressed bytes")
        evidence[name] = dict(frames=n, decoded_bytes=len(raw), compressed_bytes=len(packets),
            source_bytes=source.stat().st_size, geometry=[w,h], fps=[num,den], chroma="left", range="limited",
            all_decoded_planes_equal=True, all_encoded_packet_boundaries_clocks_and_bytes_equal=True)
    return jobs, evidence


def timed(cmd, env):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter_ns()
    execute(cmd, env, subprocess.DEVNULL)
    wall = time.perf_counter_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    user = round((after.ru_utime - before.ru_utime)*1e9)
    system = round((after.ru_stime - before.ru_stime)*1e9)
    return dict(wall_ns=wall, user_ns=user, system_ns=system, cpu_ns=user+system)


def measure(jobs, env):
    rng = random.Random(SEED)
    cases = list(dict.fromkeys(key[:2] for key in jobs))
    orders = {}
    for case in cases:
        order = [("vive","stock"), ("stock","vive")] * (BLOCKS//2)
        rng.shuffle(order)
        orders[case] = order
    warm = list(jobs.values())
    rng.shuffle(warm)
    for cmd in warm:
        execute(cmd, env, subprocess.DEVNULL)
    rows = []
    for b in range(BLOCKS):
        rng.shuffle(cases)
        for case in cases:
            for position, arm in enumerate(orders[case][b], 1):
                rows.append(dict(block=b+1, workload=case[0], leg=case[1], position=position, arm=arm,
                                 **timed(jobs[(*case,arm)], env)))
    return rows


def dist(values):
    low, med, high = statistics.quantiles(values, n=4, method="inclusive")
    return {"median":med, "q25":low, "q75":high}


def summaries(rows):
    result = {}
    for name, leg in dict.fromkeys((r["workload"], r["leg"]) for r in rows):
        sub = [r for r in rows if (r["workload"],r["leg"]) == (name,leg)]
        pair = [{r["arm"]:r for r in sub if r["block"] == b} for b in range(1, BLOCKS+1)]
        cells = {}
        for arm in ("stock","vive"):
            samples = [p[arm] for p in pair]
            cells[arm] = {k:dist([r[k+"_ns"]/1e6 for r in samples]) for k in ("wall","user","system","cpu")}
            cells[arm]["cpu_per_wall"] = dist([r["cpu_ns"]/r["wall_ns"] for r in samples])
        for k in ("cpu","wall"):
            cells["paired_"+k+"_ratio"] = dist([p["vive"][k+"_ns"]/p["stock"][k+"_ns"] for p in pair])
            cells["paired_"+k+"_delta_ms"] = dist([(p["vive"][k+"_ns"]-p["stock"][k+"_ns"])/1e6 for p in pair])
        result.setdefault(name,{})[leg] = cells
    return result


def tsv(rows, path):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def environment():
    return {k:v for k,v in os.environ.items() if not k.startswith(("VIVE_RECODE_","VIVE_ENCODE_","VIVE_TRANSCODE_"))}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fixtures",type=Path,default=FIXTURES)
    p.add_argument("--scratch",type=Path,required=True)
    p.add_argument("--run",type=Path,help="write raw TSV + summary JSON here after the qualification")
    a = p.parse_args()
    receipt = json.loads(OFFICIAL.read_text())
    programs = paths(receipt)
    env = environment()
    jobs, evidence = qualify(programs,a.fixtures,a.scratch,env,receipt)
    if not a.run:
        print(json.dumps(evidence,indent=2))
        return
    def norm(x):
        return str(x).replace(str(a.fixtures.resolve()),"$FIXTURES").replace(str(a.scratch.resolve()),"$SCRATCH").replace(str(ROOT),"$VIVE_ROOT")
    result = {k:receipt[k] for k in ("public_revision","core_revision","library_revision","library_patch_revision",
        "ffmpeg_reference_pin","executable_paths","native_codec_objects_identical","stock_build","hybrid_build")}
    result.update(qualification=evidence, creation="fresh sequential processes, stdout = /dev/null",
        host=dict(cpu=receipt["host"]["cpu"], platform=platform.platform(),python=platform.python_version(),
                  logical_cpus=os.cpu_count(),affinity="macOS default"),
        rounds=BLOCKS, seed=SEED, warmup="one full untimed run per arm/case after qualification",
        commands={"/".join(k):[norm(x) for x in v] for k,v in jobs.items() if k[0]=="large"},
        user_system_clock="getrusage(RUSAGE_CHILDREN) deltas in ns; child sequential",
        wall_clock="perf_counter_ns around process launch through completion", load_start=os.getloadavg(),
        started_utc=datetime.now(timezone.utc).isoformat())
    rows=measure(jobs,env)
    result.update(ended_utc=datetime.now(timezone.utc).isoformat(),load_end=os.getloadavg(),rows=len(rows),
        summary=summaries(rows),raw=a.run.with_suffix(".tsv").name)
    tsv(rows,a.run.with_suffix(".tsv"))
    a.run.write_text(json.dumps(result,indent=2)+"\n")


if __name__ == "__main__":
    main()
