"""Time registered FFmpeg filters, codecs and hashes on preloaded inputs."""
import argparse
from functools import cache
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avcodec_client import compile_client


def cases(samples, stock, work):
    @cache
    def clip(w, h):
        path = work / f"{w}x{h}.yuv"
        subprocess.run([stock/"ffmpeg", "-v", "error", "-threads", "1", "-i", samples/"h264/crew_cif.nal",
                        "-frames:v", "6", "-an", "-vf", f"scale={w}:{h}", "-pix_fmt", "yuv420p",
                        "-threads:v", "1", "-f", "rawvideo", path], check=True)
        return str(w), str(h), str(path)

    for interp in ("near", "linear", "cubic"):
        yield "v360/" + interp, ["filter", 72, "v360", *clip(640,360),
                                  f"e:flat:{interp}:w=320:h=180:yaw=11:pitch=-7"]
    yield "v360/atlas", ["filter",48,"v360",*clip(432,288),"c3x2:e:lagrange9:w=336:h=192:roll=17"]
    for mode in ("lowpass", "flat", "acolor"):
        yield "waveform/" + mode, ["filter", 18, "waveform", *clip(640,360), f"filter={mode}:components=7"]
    yield "waveform/row", ["filter",24,"waveform",*clip(432,288),"filter=aflat:components=3:m=row:d=parade"]
    for codec in ("mpeg2video","mpeg4"):
        yield "encode/"+codec, ["encode",60,codec,*clip(352,288)]
    corpus = samples / "jpeg2000/itu-iso"
    for name,path in (("baseline","codestreams_profile0/p0_01.j2k"), ("high-throughput","codestreams_profile1/hifi_ht1_02.j2k")):
        yield "jpeg2000/"+name, ["decode",20,"jpeg2000",str(corpus/path)]
    for bits in (160,256,512):
        for size in (36,1531,65536):
            count = (16*1024*1024)//(size+64)
            yield f"sha{bits}/{size}", ["digest",count,bits,size]


def run(products, args, work):
    programs = {tag: compile_client(folder, HERE/"registered_timing.c", work/tag) for tag,folder in products.items()}
    env = os.environ.copy()
    if args.portable:
        env["VIVE_BENCH_PORTABLE"] = "1"
    report = {}
    for case, command in cases(args.samples, products["stock"], work):
        if not case.startswith(args.case):
            continue
        counts = {tag: [] for tag in programs}
        obs = None
        for i in range(args.repeats):
            order = list(programs)
            if i % 2:
                order.reverse()
            for tag in order:
                data = subprocess.check_output([programs[tag], *map(str,command)], text=True, env=env)
                setup, batch, value = map(int,data.split())
                if obs is None:
                    obs = value
                if obs != value:
                    raise ValueError(f"{case}, {tag}: observation {value}, expected {obs}")
                counts[tag].append({"setup_us":setup, "batch_us":batch})
        unit_ns = {k:statistics.median(x["batch_us"]*1000/command[1] for x in rows)
                   for k,rows in counts.items()}
        setup_us = {k:statistics.median(x["setup_us"] for x in rows) for k,rows in counts.items()}
        report[case] = {"command":command,"observation":obs,"runs":counts,
                        "median_setup_us":setup_us,"median_ns":unit_ns}
        print(f"{case:27s} {unit_ns['stock']:11.1f} {unit_ns['vive']:11.1f} ns "
              f"{unit_ns['vive']/unit_ns['stock']:.2f}x",flush=True)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("vive",type=Path)
    parser.add_argument("--samples",type=Path,required=True)
    parser.add_argument("--previous",type=Path,help="also time an earlier Vive build in each round")
    parser.add_argument("--portable",action="store_true",help="disable optional FFmpeg CPU features")
    parser.add_argument("--report",type=Path,required=True)
    parser.add_argument("--repeats",type=int,default=6)
    parser.add_argument("--case",default="",help="run cases whose name begins with this prefix")
    args=parser.parse_args()
    products={"stock":args.stock.resolve(),"vive":args.vive.resolve()}
    if args.previous:
        products["previous"] = args.previous.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        results=run(products,args,Path(tmp))
    if not results:
        parser.error("no matching case")
    args.report.write_text(json.dumps(results,indent=2)+"\n")
