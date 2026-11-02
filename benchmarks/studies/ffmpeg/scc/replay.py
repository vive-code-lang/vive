#!/usr/bin/env python3
"""Measure four complete registered AVFormat SCC lifetimes with a stock packet oracle."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import statistics
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = next((p for p in HERE.parents if (p / "ports/ffmpeg/scc/qualification.json").is_file()), Path.cwd())


def packet_bytes(text):
    data = bytearray()
    for line in text.splitlines():
        if ":" in line:
            data.extend(bytes.fromhex(line.partition(": ")[2][:39]))
    return bytes(data)


def prepare_oracle(origin, sample, dest):
    dest.mkdir(parents=True, exist_ok=True)
    entries = "stream=time_base,codec_name:packet=stream_index,pts,dts,duration,pos,flags,size,data"
    info = json.loads(subprocess.check_output([origin["ffprobe"], "-v", "error", "-show_streams", "-show_packets",
                                              "-show_data", "-show_entries", entries, "-of", "json", sample]))
    stream, = info["streams"]
    packets = info["packets"]
    numerator, denominator = map(int, stream["time_base"].split("/"))
    assert stream["codec_name"] == "eia_608" and len(packets) == 120
    packet_file = dest / "packets.bin"
    payload_size = 0
    with packet_file.open("wb") as out:
        out.write(struct.pack("<4sIII", b"SCC1", len(packets), numerator, denominator))
        for p in packets:
            data = packet_bytes(p["data"])
            assert len(data) == int(p["size"]) and int(p["stream_index"]) == 0
            flags = sum(value for flag, value in (("K",1),("C",2),("D",4),("T",8),("d",16)) if flag in p["flags"])
            out.write(struct.pack("<qqqqII", int(p["pts"]), int(p["dts"]), int(p.get("duration",0)),
                                  int(p["pos"]), flags, len(data)))
            out.write(data)
            payload_size += len(data)
    remux = dest / "expected.scc"
    subprocess.run([origin["ffmpeg"], "-nostdin", "-v", "error", "-y", "-bitexact", "-i", sample,
                    "-map", "0", "-c", "copy", "-f", "scc", remux], check=True)
    assert payload_size == 8544 and remux.stat().st_size == 15819
    return packet_file, remux, {"packets":len(packets), "caption_bytes":payload_size,
                                "source_bytes":sample.stat().st_size, "remux_bytes":remux.stat().st_size,
                                "time_base":stream["time_base"]}


def selected_arms(sdks, requested, full):
    if requested:
        names = requested
    elif full:
        names = list(sdks)
    else:
        checked = [name for name in sdks if name not in ("stock", "stock-repeat") and not name.startswith("native-unit-")]
        candidate = next((name for name in ("historical", "after") if name in checked), checked[0])
        names = ["stock", "stock-repeat", candidate, "native-unit-" + candidate]
    return list(dict.fromkeys(names))


def invoke(binary, job, sample, packet_file, remux, lifetimes, profile=None, valgrind="valgrind"):
    cmd = [binary, job, sample, packet_file, remux, str(lifetimes)]
    if profile:
        cmd = [valgrind, "--tool=callgrind", "--instr-atstart=no", "--cache-sim=no", "--branch-sim=no",
               "--callgrind-out-file="+str(profile), "--log-file="+str(profile.with_suffix(".log")), *cmd]
    result = subprocess.run(cmd, capture_output=True, check=True)
    witness = json.loads(result.stdout)
    expected = {"job":job, "lifetimes":lifetimes, "packet_count":120*lifetimes,
                "payload_bytes":8544*lifetimes, "output_bytes":15819*lifetimes if job=="write" else 0}
    assert witness == expected, (binary, job, witness)
    if not profile:
        return witness, None
    return witness, marked_instructions(profile)


def marked_instructions(profile):
    # STOP resets the simulator. The named dump retains the measured region.
    marked = Path(str(profile) + ".1")
    lines = marked.read_text().splitlines()
    fields = dict(line.split(": ", 1) for line in lines if line.startswith(("events: ", "summary: ", "totals: ")))
    if not any(line.startswith("desc: Trigger:") and "SCC lifetime region" in line for line in lines):
        raise ValueError(f"{marked} does not contain the SCC lifetime region")
    total = int(fields["totals"])
    if fields["events"] != "Ir" or not (0 < total < 2**63 and 0 < int(fields["summary"]) < 2**63):
        raise ValueError(f"{marked} has invalid SCC instruction counts {fields}")
    return total


def qualify_public(repo, config, sdk, arms, sample, work):
    builds = config["builds"][sdk]
    records = {}
    for arm in arms:
        if arm not in builds or arm in {"stock", "stock-repeat"}:
            continue
        dest = work / sdk / ("public-" + arm)
        dest.mkdir(parents=True, exist_ok=True)
        with (dest / "stdout.log").open("wb") as log:
            subprocess.run([sys.executable, "-I", repo/"ports/ffmpeg/scc/check.py", "--stock", builds["stock"],
                            "--vive", builds[arm], "--samples", sample.parent.parent, "--out", dest],
                           stdout=log, stderr=subprocess.STDOUT, check=True)
        result = json.loads((dest/"qualification.json").read_text())
        assert len(result["cases"]) == 17 and set(result["decoded_header_bytes"].values()) == {576}
        records[arm] = {"cases":len(result["cases"]), "fate":result["original_fate"],
                        "decoded_header_bytes":result["decoded_header_bytes"]}
    return records


def execute(args, work):
    config = json.loads((args.cache/"scc-lifetime/build.json").read_text())
    sample = Path(config["sample"])
    sdks = args.sdk or (list(config["sdks"]) if args.full else ["official"])
    jobs = ["read", "write"] if args.job=="both" else [args.job]
    repeats = args.repeats or (2 if args.full else 1)
    tasks, controls, public = [], {}, {}
    for sdk in sdks:
        available = config["sdks"][sdk]
        arms = selected_arms(available, args.arm, args.full)
        packet_file, remux, controls[sdk] = prepare_oracle(config["origins"][sdk], sample, work/sdk)
        if args.full:
            public[sdk] = qualify_public(args.repo,config,sdk,arms,sample,work)
        for arm in arms:
            for job in jobs:
                tasks.append((sdk,arm,job,available[arm][job],packet_file,remux))
    def measure(task):
        sdk, arm, job, binary, packet_file, remux = task
        witness, _ = invoke(binary,job,sample,packet_file,remux,args.lifetimes)
        values = []
        if not args.check_only:
            for i in range(repeats):
                profile = work/sdk/f"{arm}-{job}-{i+1}.callgrind"
                _, ir = invoke(binary,job,sample,packet_file,remux,args.lifetimes,profile,args.valgrind)
                values.append(ir)
        return {"source":sdk,"arm":arm,"job":job,"witness":witness,"guest_instructions":values,
                "median_guest_instructions":statistics.median(values) if values else None}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        observations = list(pool.map(measure,tasks))
    archive=json.loads((args.repo/"ports/ffmpeg/scc/qualification.json").read_text())["instructions"]
    return {
        "sample":sample.name,"timed_lifetimes":args.lifetimes,"event":"Ir","repeats":repeats,
        "scope":"The reader opens the original file with AVFormat, verifies every packet against independent stock ffprobe metadata and bytes, reads EOF, and closes. The writer opens a dynamic AVIO stream, writes the header, the same packets and the trailer, checks all remux bytes against stock ffmpeg and releases the stream. Oracle construction and witness printing are outside the marks.",
        "historical_scope":archive["operation"],"historical_ir":archive["by_source"],
        "oracles":controls,"public_qualification":public,"observations":observations,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO, help="Vive checkout with the public SCC checks and history")
    parser.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_FFMPEG_CACHE",REPO/".research-cache/ffmpeg-products")))
    parser.add_argument("--sdk",action="append",choices=["official","git"])
    parser.add_argument("--arm",action="append",help="select one named registered or native-unit SDK")
    parser.add_argument("--job",choices=["both","read","write"],default="both")
    parser.add_argument("--full",action="store_true",help="all prepared sources/arms, two Ir records and the public FATE/AVIO checks")
    parser.add_argument("--check-only",action="store_true",help="verify complete packet metadata, payload and output without Callgrind")
    parser.add_argument("--lifetimes",type=int,default=4)
    parser.add_argument("--repeats",type=int)
    parser.add_argument("--jobs",type=int,default=4,help="concurrent independent instruction profiles")
    parser.add_argument("--valgrind",default="valgrind")
    parser.add_argument("--report",type=Path)
    parser.add_argument("--artifacts",type=Path,help="keep the oracle, profiles, logs and public checks")
    args = parser.parse_args()
    if args.lifetimes < 1 or args.jobs < 1 or (args.repeats is not None and args.repeats < 1):
        parser.error("Lifetimes, repeats and jobs must be positive.")
    args.cache = args.cache.resolve()
    start = time.monotonic()
    if args.artifacts:
        args.artifacts.mkdir(parents=True,exist_ok=True)
        report = execute(args,args.artifacts.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vive-scc-lifetimes-") as scratch:
            report = execute(args,Path(scratch))
    report["wall_seconds"] = round(time.monotonic()-start,3)
    if args.report:
        args.report.parent.mkdir(parents=True,exist_ok=True)
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    for r in report["observations"]:
        print(r["source"],r["arm"],r["job"],r["witness"]["packet_count"],r["guest_instructions"])
    print(f"{len(report['observations'])} qualified source/arm/jobs in {report['wall_seconds']:.2f} s")


if __name__=="__main__":
    main()
