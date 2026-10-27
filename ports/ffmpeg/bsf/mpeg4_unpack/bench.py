"""Time the public MPEG-4 filter and complete FFmpeg remux on real packet sequences."""
import argparse
import itertools
import json
import os
from pathlib import Path
import statistics
import struct
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.mpeg4_unpack.check import original_packets
from bsf.pcm_rechunk.bench import measure, ticks
from upstream.avclient import client_link

ARMS = ("stock", "external", "local")


def build_client(product, output):
    link = client_link(product)
    link[link.index("ffprobe_g")] = str(output)
    subprocess.run([link[0], "-O3", "-I.", "-Isrc", HERE / "bench_filter.c", *link[1:]],
                   cwd=product, check=True)


def measurements(commands, direct, sibling, groups):
    rows = []
    arms = tuple(commands)
    for _ in range(groups):
        for order in itertools.permutations(arms):
            while True:
                before = ticks(sibling)
                time.sleep(0.04)
                start = ticks(sibling)
                if start[0] == before[0] or start[1] - before[1] < .9 * (start[0] - before[0]):
                    continue
                row = {"order": order}
                for arm in order:
                    if direct:
                        child = subprocess.Popen(commands[arm], stdout=subprocess.PIPE)
                        out, _ = child.communicate()
                        assert child.returncode == 0
                        packets, size, ns = map(int, out.split())
                        row[arm] = dict(packets=packets, bytes=size, cpu_ns=ns, pid=child.pid)
                    else:
                        row[arm] = measure(commands[arm], 5)
                end = ticks(sibling)
                total, idle = end[0] - start[0], end[1] - start[1]
                row.update(sibling_ticks=[total, idle], kept=total > 0 and idle >= .9 * total)
                rows.append(row)
                if direct:
                    assert len({(row[a]["packets"], row[a]["bytes"]) for a in arms}) == 1
                if row["kept"]:
                    break
    ratios = {}
    pairs = [("external", "stock"), ("local", "stock"), ("local", "external")]
    if "previous" in arms:
        pairs += [("previous", "stock"), ("local", "previous")]
    for a, b in pairs:
        values = [row[a]["cpu_ns"] / row[b]["cpu_ns"] for row in rows if row["kept"]]
        ratios[a + "/" + b] = dict(median=statistics.median(values),
                                    iqr=statistics.quantiles(values, method="inclusive")[::2])
    return dict(ratios=ratios, rows=rows, commands={a: list(map(str, cmd)) for a, cmd in commands.items()})


def grade(builds, films, work, cpu, groups):
    os.sched_setaffinity(0, {cpu})
    mask = int(Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings")
               .read_text().replace(",", ""), 16)
    sibling, = (n for n in range(mask.bit_length()) if n != cpu and mask & (1 << n))
    work.mkdir(parents=True, exist_ok=True)
    clients = {}
    for name, product in builds.items():
        (work / name).mkdir(exist_ok=True)
        clients[name] = work / name / "client"
        build_client(product, clients[name])
    report = dict(cpu=cpu, sibling=sibling, cells=[])
    for film in films:
        extra, packets = original_packets(builds["stock"], film)
        series = work / (film.name + ".packets")
        with series.open("wb") as out:
            for packet in (extra, *packets):
                out.write(struct.pack("=I", len(packet)))
                out.write(packet)
        loops = max(16, 64 * 1024 * 1024 // sum(map(len, packets)))
        direct, whole = {}, {}
        verified, remuxed = {}, {}
        for arm in builds:
            output = work / arm / (film.name + ".avbsf")
            subprocess.run([clients[arm], series, "1", output], stdout=subprocess.DEVNULL, check=True)
            verified[arm] = output.read_bytes()
            direct[arm] = [clients[arm], series, str(loops)]
            container = work / arm / (film.name + ".avi")
            command = [builds[arm] / "ffmpeg", "-y", "-nostdin", "-v", "error", "-fflags", "+bitexact",
                       "-i", film, "-map", "0:v:0", "-c:v", "copy", "-bsf:v", "mpeg4_unpack_bframes",
                       "-fflags", "+bitexact", "-map_metadata", "-1", "-f", "avi", container]
            subprocess.run(command, check=True)
            remuxed[arm] = container.read_bytes()
            whole[arm] = command
        assert all(value == verified["stock"] for value in verified.values())
        assert all(value == remuxed["stock"] for value in remuxed.values())
        for path, commands in (("filter", direct), ("ffmpeg", whole)):
            row = measurements(commands, path == "filter", sibling, groups)
            row.update(scope=path, file=film.name, input_packets=len(packets),
                       payload_bytes=sum(map(len, packets)), loops=loops if path == "filter" else 5,
                       avbsf_bytes=len(verified["stock"]), container_bytes=len(remuxed["stock"]))
            report["cells"].append(row)
            (work / "timing.json").write_text(json.dumps(report, indent=2) + "\n")
            print(film.name, path, row["ratios"], flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in (*ARMS, "work"):
        p.add_argument("--" + name, required=True, type=Path)
    p.add_argument("--previous", type=Path, help="include the previous checked build in each paired group")
    p.add_argument("--files", nargs="+", type=Path, required=True)
    p.add_argument("--cpu", type=int, required=True)
    p.add_argument("--per-order", type=int, default=3)
    args = p.parse_args()
    arms = (*ARMS, "previous") if args.previous else ARMS
    grade({k: getattr(args, k).resolve() for k in arms}, [f.resolve() for f in args.files],
          args.work.resolve(), args.cpu, args.per_order)
