"""Compare the registered G.728 decoder against FFmpeg and the ITU test vector."""
import argparse
import json
from pathlib import Path
import platform
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.registered_client import link_client


def stream():
    # Each of the 1024 shape/gain pairs appears once in a shuffled sequence.
    pairs = list(range(1024))
    random.Random(728).shuffle(pairs)
    return b"".join(sum(pairs[i+j] << ((3-j)*10) for j in range(4)).to_bytes(5, "big")
                    for i in range(0, len(pairs), 4))


def compare(label, pcm):
    stock, checked = pcm
    if stock != checked:
        index = next((i for i, pair in enumerate(zip(stock, checked)) if pair[0] != pair[1]),
                     min(len(stock), len(checked))) // 4
        words = [p[index*4:index*4+4].hex() for p in pcm]
        raise ValueError(f"{label}: first different float at {index}, words {words}, "
                         f"byte lengths {[len(p) for p in pcm]}")


def check(stock, checked, samples, out):
    out.mkdir(parents=True, exist_ok=True)
    report = {"machine": platform.machine(), "fate": {}, "imports": {}, "cases": {}}
    clients, formats, official = [], [], []
    for role, build in (("stock", stock), ("surface", checked)):
        subprocess.run(["make", "SAMPLES=" + str(samples), "fate-g728"], cwd=build, check=True)
        fate = (build/"tests/data/fate/g728.rep").read_text().split(":")[:2]
        assert fate == ["g728", "0"], fate
        report["fate"][role] = 0
        cmd = [build/"ffmpeg", "-v", "error", "-i", samples/"g728/CW3.g728",
               "-f", "f32le", "-c:a", "pcm_f32le", "pipe:1"]
        official.append(subprocess.check_output(cmd))
        symbols = subprocess.check_output(["nm", "-u", build/"libavcodec/g728dec.o"], text=True)
        names = {line.split()[-1].lstrip("_") for line in symbols.splitlines() if line.split()}
        report["imports"][role] = sorted(name for name in names if name.startswith("vive_"))
        clients.append(link_client(build, HERE/"api.c", out/(role+"-api")))
        formats.append(link_client(build, HERE/"format_api.c", out/(role+"-format")))
        symbols = subprocess.check_output(["nm", "-u", build/"libavformat/g728dec.o"], text=True)
        names = {line.split()[-1].lstrip("_") for line in symbols.splitlines() if line.split()}
        report["imports"][role + "_demux"] = sorted(n for n in names if n.startswith("vive_"))
    compare("CW3", official)
    assert len(official[0]) == 2*(samples/"g728/OUTA3.BIN").stat().st_size
    report["official_samples"] = len(official[0])//4
    report["demux"] = {}
    for size, maximum, error in ((0,127,0), (1,1,0), (4,3,1), (5,1,0), (1019,127,0),
                                  (1020,63,0), (1021,7,1), (2041,127,0), (3075,1,1)):
        traces = [subprocess.check_output([exe, str(size), str(maximum), str(error)]) for exe in formats]
        if traces[0] != traces[1]:
            raise ValueError(("raw demux", size, maximum, error, traces))
        lines = traces[0].decode().splitlines()
        assert "stream 8000 16000 5 64 1/8000" in lines, lines
        packets = [line.split() for line in lines if line.startswith("packet ")]
        assert sum(int(row[1]) for row in packets) == size
        assert all(int(row[3]) == int(row[1])//5*20 for row in packets)
        report["demux"][f"{size}-{maximum}-{error}"] = {"packets": len(packets), "bytes": size,
                                                       "end": lines[-1]}
    payload = stream()
    cases = [(f"round-{r}", 5, "normal", r, 0, payload) for r in range(4)]
    cases += [(m, 5, m, 0, 0, payload) for m in ("bitexact", "flush", "replay", "refuse")]
    cases += [("grouped", 65, "normal", 0, 44100, payload),
              ("all-at-once", len(payload), "normal", 0, 8000, payload),
              ("clipping", 25, "normal", 0, 0, bytes.fromhex("ffffffffff")*256)]
    cases += [(f"short-{n}", 5, "normal", 0, 0, bytes(n)) for n in range(1,5)]
    cases += [(f"tail-{n}", 5+n, "normal", 0, 0, payload[:5+n]) for n in range(1,5)]
    normal = None
    for label, step, mode, rounding, rate, encoded in cases:
        source = out/"input.g728"
        source.write_bytes(encoded)
        events, pcm = [], []
        for exe in clients:
            dest = out/(exe.name+".pcm")
            p = subprocess.run([exe, source, dest, str(step), mode, str(rounding), str(rate)],
                               capture_output=True, check=True)
            events.append((p.stdout,p.stderr))
            pcm.append(dest.read_bytes())
        if events[0] != events[1]:
            raise ValueError((label, "different API events or diagnostics", events))
        compare(label, pcm)
        trace = events[0][0].decode().splitlines()
        frames = sum(line.startswith("frame ") for line in trace)
        if label == "round-0":
            normal = pcm[0]
            assert frames == 256 and len(normal) == 20480
        if label in ("bitexact", "flush", "grouped", "all-at-once"):
            assert pcm[0] == normal
        if label == "all-at-once": assert frames == 1
        if label == "refuse": assert frames == 1
        if label.startswith("short"): assert frames == 0
        if label.startswith("tail"): assert frames == 1
        if label == "replay": assert frames == 257 and pcm[0][:-80] == normal
        report["cases"][label] = {"events":len(trace), "frames":frames, "pcm_bytes":len(pcm[0])}
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "checked", "samples", "out"):
        p.add_argument("--"+key, required=True, type=Path)
    args = p.parse_args()
    result = check(*(getattr(args,k).resolve() for k in ("stock","checked","samples","out")))
    (args.out/"result.json").write_text(json.dumps(result, indent=2)+"\n")
    print("G.728:", result["official_samples"], "official samples,", len(result["cases"]),
          "public API sequences matched stock")
