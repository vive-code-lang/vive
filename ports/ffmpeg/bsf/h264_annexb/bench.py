"""Time original packet lists through the public BSF and through complete FFmpeg commands."""
import argparse
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def ticks(cpu):
    rows = next(line.split() for line in Path("/proc/stat").read_text().splitlines() if line.startswith(f"cpu{cpu} "))
    values = list(map(int, rows[1:9]))
    return sum(values), values[3] + values[4]


def cc(product, exe, codec="h264", filter_name=None):
    flags = client_link(product)
    flags[flags.index("ffprobe_g")] = str(exe)
    name = filter_name or codec + "_mp4toannexb"
    define = ["-DFILTER_CODEC=AV_CODEC_ID_" + codec.upper(), '-DFILTER_NAME="' + name + '"']
    subprocess.run([flags[0], "-O3", *define, "-I.", "-Isrc", HERE/"bench.c", *flags[1:]], cwd=product, check=True)


def trial(mode, product, tool, film, count, codec="h264", filter_name=None):
    if mode == "api":
        r = subprocess.run([tool, film, str(count)], capture_output=True, check=True)
        ns, *witness = map(int, r.stdout.split())
        return ns, witness
    command = [product/"ffmpeg", "-v", "error", "-i", film, "-map", "0:v:0", "-c:v", "copy",
               "-bsf:v", filter_name or codec + "_mp4toannexb", "-f", codec, "pipe:1"]
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    subprocess.run(command, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    ns = round((after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime) * 1e9)
    return ns, []


def scores(pairs, arms):
    if not pairs:
        return {}
    result = {}
    for arm in arms:
        ratios = [row[arm]/row["stock"] for row in pairs]
        result[arm] = {"cpu_ns":statistics.median(row[arm] for row in pairs),
                       "ratio":statistics.median(ratios),
                       "quartiles":statistics.quantiles(ratios, n=4, method="inclusive") if len(ratios)>1 else []}
    return result


def measure(tools, products, films, work, cpu, minimum, count, seconds, codec="h264", filter_name=None,
            balanced=False):
    os.sched_setaffinity(0, {cpu})
    sibling_list = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text()
    sibling = next(i for i in range(os.cpu_count()) if i != cpu and
                   Path(f"/sys/devices/system/cpu/cpu{i}/topology/thread_siblings_list").read_text() == sibling_list)
    results = []
    arms = list(products)
    for film in films:
        for mode in ("api", "command"):
            expected = trial(mode, products["stock"], tools["stock"], film, count, codec, filter_name)[1]
            for arm in arms[1:]:
                assert trial(mode, products[arm], tools[arm], film, count, codec, filter_name)[1] == expected
            pairs = []
            quiet = []
            start = time.monotonic()
            while time.monotonic() - start < seconds:
                index = len(quiet) if balanced else len(pairs)
                shift = index % len(arms)
                order = arms[shift:] + arms[:shift]
                if index // len(arms) % 2:
                    order.reverse()
                row = {"order":order}
                begin = ticks(sibling)
                for arm in order:
                    row[arm], witness = trial(mode, products[arm], tools[arm], film, count, codec, filter_name)
                    assert witness == expected
                end = ticks(sibling)
                row["total"], row["idle"] = end[0]-begin[0], end[1]-begin[1]
                pairs.append(row)
                if row["idle"] >= 0.9 * row["total"]:
                    quiet.append(row)
                if len(quiet) >= minimum and (balanced or len(pairs) % (2 * len(arms)) == 0):
                    break
            results.append(dict(file=film.name, mode=mode, filter=filter_name or codec + "_mp4toannexb",
                                cpu=cpu, sibling=sibling, witness=expected,
                                rounds=len(pairs), quiet_rounds=len(quiet), all=scores(pairs,arms),
                                quiet=scores(quiet,arms), pairs=pairs))
            (work/"timing.json").write_text(json.dumps(results, indent=2)+"\n")
            print(film.name, mode, len(quiet), len(pairs),
                  {arm:round(v["ratio"],4) for arm,v in results[-1]["quiet"].items()}, flush=True)
            if balanced and len(quiet) < minimum:
                raise RuntimeError(f"{film.name} {mode}: admitted {len(quiet)} of {minimum} rounds")
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--codec", default="h264", help="FFmpeg codec and elementary muxer name")
    p.add_argument("--filter", help="registered filter name (default: the codec's MP4-to-Annex-B filter)")
    p.add_argument("--build", type=Path, required=True, help="directory containing named stock and Vive builds")
    p.add_argument("--compare", action="append", default=[], metavar="NAME=PROGRAM_DIR")
    p.add_argument("--film", type=Path, action="append", required=True)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--cpu", type=int, required=True)
    p.add_argument("--pairs", type=int, default=24, help="minimum rounds with at least 90%% sibling idle ticks")
    p.add_argument("--balanced", action="store_true", help="retry each order until it passes the idle threshold")
    p.add_argument("--seconds", type=float, default=120, help="maximum time per cell; all rounds are retained")
    p.add_argument("--bytes", type=int, default=64<<20)
    a = p.parse_args()
    if a.filter is None and a.codec not in ("h264", "hevc", "vvc"):
        p.error("--filter is required for this codec")
    w = a.work.resolve()
    w.mkdir(exist_ok=True, parents=True)
    products = {arm:a.build.resolve()/arm for arm in ("stock", "vive")}
    for item in a.compare:
        name, path = item.split("=", 1)
        products[name] = Path(path).resolve()
    if a.balanced and a.pairs % (2 * len(products)):
        p.error("--balanced needs a full number of rotation cycles")
    tools = {name:w/("benchmark-"+name) for name in products}
    for name in products:
        cc(products[name], tools[name], a.codec, a.filter)
    measure(tools, products, [f.resolve() for f in a.film], w, a.cpu, a.pairs, a.bytes, a.seconds, a.codec,
            a.filter, a.balanced)
