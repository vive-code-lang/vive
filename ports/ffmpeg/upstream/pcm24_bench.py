"""Time actual stock/substituted PCM S24BE AVCodec send/receive calls."""

import argparse
import csv
import json
from pathlib import Path
import platform
import random
import re
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from pcm24_build import OUT, PORT, configured
from reference import REVISION
from y4m_build import ffmpeg_link


def driver(build, scratch, name=None, archive=None):
    args = ffmpeg_link(build)
    name = name or build.name
    obj, exe = scratch/("timing-"+name+".o"), scratch/("timing-"+name)
    if archive:
        args[args.index("-lvive_pcm24")] = str(archive)
    subprocess.run([args[0],"-std=c11","-O3","-I",build/"src","-I",build,
                    "-c",HERE/"pcm24_timing.c","-o",obj],check=True)
    args = [a for a in args if not(a.startswith("fftools/") and a.endswith(".o"))]
    i = args.index("ffmpeg_g")
    args[i:i+1] = [str(exe),str(obj)]
    subprocess.run(args,cwd=build,check=True)
    return exe


def text_size(obj):
    if sys.platform == "darwin":
        output = subprocess.check_output(["size","-m",obj],text=True)
        return int(re.search(r"Section \(__TEXT, __text\): (\d+)",output)[1])
    output = subprocess.check_output(["size","-A",obj],text=True)
    return sum(int(line.split()[1]) for line in output.splitlines() if line.startswith(".text"))


def benchmark(builds, out, blocks, cycles):
    if blocks < 2 or blocks % 2 or cycles < 1:
        raise ValueError("use positive cycles and an even number of blocks")
    rows = []
    roles = ("stock","vive")
    configurations = {role:configured(builds/role/"ffmpeg") for role in roles}
    assert len(configurations["vive"]) == len(configurations["stock"])+4
    assert configurations["vive"][:-4] == configurations["stock"]
    sizes = {}
    for role in roles:
        build = builds/role
        obj = build/"libavcodec/pcm.o"
        sizes[role] = {"pcm_object_file_bytes":obj.stat().st_size,"pcm_text_bytes":text_size(obj),
                       "ffmpeg_file_bytes":(build/"ffmpeg").stat().st_size}
    generated = sorted((builds/"link").glob("*.o"))
    sizes["vive"]["generated_text_bytes"] = {o.name:text_size(o) for o in generated}
    sizes["vive"]["archive_file_bytes"] = (builds/"link/libvive_pcm24.a").stat().st_size
    jobs = [(op,n) for op in ("encode","decode") for n in (160,4096)]
    rng = random.Random(20261026)
    orders = {}
    for job in jobs:
        orders[job] = [i%2 for i in range(blocks)]
        rng.shuffle(orders[job])
    with tempfile.TemporaryDirectory(prefix="vive-pcm24-avcodec-") as path:
        exes = {role:driver(builds/role,Path(path)) for role in roles}
        for block in range(blocks):
            rng.shuffle(jobs)
            for op,n in jobs:
                pair = roles[::-1] if orders[op,n][block] else roles
                for rank,role in enumerate(pair):
                    result = subprocess.check_output([exes[role],op,str(n),str(cycles)],text=True)
                    elapsed,calls,verified = map(int,result.split())
                    assert verified == 327680 and calls*n == verified*cycles
                    rows.append((block,rank,op,n,role,elapsed,calls,verified))
    out.mkdir(exist_ok=True,parents=True)
    with (out/"upstream-timings.tsv").open("w") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(("block","order","direction","samples_per_packet","program","total_ns",
                    "timed_calls","untimed_verified_samples"));w.writerows(rows)
    summary = []
    for op,n in sorted(jobs):
        by = {k:{r[4]:r[5]/r[6] for r in rows if (r[0],r[2],r[3])==(k,op,n)} for k in range(blocks)}
        ratios=[p["vive"]/p["stock"] for p in by.values()]
        q=statistics.quantiles(ratios,method="inclusive")
        summary.append({"direction":op,"samples_per_packet":n,
                        "stock_ns_per_call":statistics.median(p["stock"] for p in by.values()),
                        "vive_ns_per_call":statistics.median(p["vive"] for p in by.values()),
                        "median_paired_vive_stock":statistics.median(ratios),"p25":q[0],"p75":q[2]})
    cpu = subprocess.check_output(["sysctl","-n","machdep.cpu.brand_string"],text=True).strip() \
        if sys.platform == "darwin" else platform.processor()
    root=PORT.parents[1]
    conf={k:[v.replace(str(root),"$VIVE_ROOT") for v in vs] for k,vs in configurations.items()}
    report={"ffmpeg_revision":REVISION,"platform":platform.platform(),"cpu":cpu,
            "compiler":subprocess.check_output(["cc","--version"],text=True).splitlines()[0],
            "affinity":"same host, no explicit CPU pin","seed":20261026,"paired_blocks":blocks,
            "cycles_per_sample":cycles,"channels":1,"corpus_samples":327680,"sizes":sizes,
            "boundary":"resident AVCodec send/receive + output unref; buffers, byte oracle and startup outside timer",
            "configure":conf,"summary":summary}
    (out/"upstream-benchmark.json").write_text(json.dumps(report,indent=2)+"\n")
    print(f"{len(rows)} paired persistent AVCodec observations")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--builds",type=Path,default=OUT)
    p.add_argument("--out",type=Path,default=PORT/"results/pcm24")
    p.add_argument("--blocks",type=int,default=16)
    p.add_argument("--cycles",type=int,default=12)
    a=p.parse_args()
    benchmark(a.builds.resolve(),a.out.resolve(),a.blocks,a.cycles)
