"""Measure complete native/checked FFmpeg commands and resident packet decoding."""
import argparse
import itertools
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.h264_annexb.bench import scores, ticks
from upstream.avclient import client_link


def trial(mode, build, exe, film, repeats):
    if mode == "decoder":
        result = subprocess.run([exe, film, str(repeats)], capture_output=True, check=True)
        cpu, *witness = map(int, result.stdout.split())
        return cpu, witness
    cmd = [build/"ffmpeg", "-nostdin", "-v", "error", "-threads", "1", "-flags", "+bitexact",
           "-idct", "simple", "-i", film, "-map", "0:v:0", "-fps_mode", "passthrough",
           "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True)
    t = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round((t.ru_utime+t.ru_stime-r.ru_utime-r.ru_stime)*1e9), []


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "prior", "vive", "work"):
        p.add_argument("--"+name, type=Path, required=True)
    p.add_argument("--input", nargs=2, action="append", required=True, metavar=("FILE","REPEATS"))
    p.add_argument("--cpu", required=True, type=int)
    p.add_argument("--per-order", default=4, type=int)
    p.add_argument("--seconds", default=300, type=float, help="maximum measured time per input/scope")
    a = p.parse_args()
    os.sched_setaffinity(0, {a.cpu})
    cpus = Path(f"/sys/devices/system/cpu/cpu{a.cpu}/topology/thread_siblings_list").read_text()
    sibling, = [i for i in range(os.cpu_count()) if i!=a.cpu and
                Path(f"/sys/devices/system/cpu/cpu{i}/topology/thread_siblings_list").read_text()==cpus]
    work = a.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    products = {name:getattr(a,name).resolve() for name in ("stock","prior","vive")}
    for name, build in products.items():
        cmd = client_link(build)
        cmd[cmd.index("ffprobe_g")] = str(work/name)
        cmd[1:1] = ["-O3","-I.","-Isrc",str(HERE/"bench.c")]
        subprocess.run(cmd, cwd=build, check=True)
    cells = []
    for file, repeats in a.input:
        film = Path(file).resolve()
        for mode in ("decoder","command"):
            def measure(arm):
                return trial(mode, products[arm], work/arm, film, int(repeats))
            _, expected = measure("stock")
            assert all(measure(n)[1] == expected for n in ("prior","vive"))
            started = time.monotonic()
            rows, admitted = [], []
            for order in list(itertools.permutations(products))*a.per_order:
                while time.monotonic()-started < a.seconds:
                    group = {"order":list(order)}
                    before = ticks(sibling)
                    for name in order:
                        group[name], witness = measure(name)
                        assert witness == expected
                    after = ticks(sibling)
                    group["total"],group["idle"] = (v-u for u,v in zip(before,after))
                    rows.append(group)
                    if group["idle"] >= 0.9*group["total"]:
                        admitted.append(group)
                        break
                else:
                    break
            cells.append(dict(file=film.name,scope=mode,cpu=a.cpu,sibling=sibling,witness=expected,
                              rounds=len(rows),admitted=len(admitted),scores=scores(admitted,products),rows=rows))
            (work/"timing.json").write_text(json.dumps(cells,indent=2)+"\n")
            assert len(admitted)==6*a.per_order, (film.name, mode, len(admitted))
            print(film.name, mode, len(rows), cells[-1]["scores"], flush=True)
