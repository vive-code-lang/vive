"""Compare the registered signal-quality reports and original audio frames."""
import argparse
import math
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from avfilter.audio_mix.qualify import build_driver
from avfilter.pcm_graph import render_pcm_graph

REPORT = re.compile(rb"(SI-SDR|SDR|PSNR) ch(\d+): (\S+) dB")


def samples(width, channels, frames, kind, second):
    rng = random.Random(218 + int(second and kind not in ("identity", "silence")))
    fmt = "<f" if width == 4 else "<d"
    data = bytearray()
    for n in range(frames):
        for channel in range(channels):
            value = rng.uniform(-1, 1) + channel / 10
            if kind == "silence":
                value = 0
            elif kind == "nonfinite" and n == 15:
                value = float("nan") if second else float("inf")
            data.extend(struct.pack(fmt, value))
    return data


def compare(stock, vive, root):
    pairs = reports = refused = 0
    paths = [root / "reference.pcm", root / "comparison.pcm"]
    for width, fmt in ((4, "fltp"), (8, "dblp")):
        pcm = f"f{width * 8}le"
        for name, label in (("asdr", b"SDR"), ("asisdr", b"SI-SDR"), ("apsnr", b"PSNR")):
            for channels, kind, enable in ((10, "noise", ""), (1, "identity", ""), (2, "silence", ""),
                                            (2, "nonfinite", ""), (3, "noise", "=enable='between(n,1,4)'")):
                length = 91
                reference = samples(width, channels, length + 12, kind, False)
                paths[0].write_bytes(reference)
                paths[1].write_bytes(samples(width, channels, length, kind, True))
                graph = (f"[0:a]aformat=sample_fmts={fmt},asetnsamples=n=7:p=0[l];"
                         f"[1:a]aformat=sample_fmts={fmt},asetnsamples=n=11:p=0[r];"
                         f"[l][r]{name}{enable},asetnsamples=n=13:p=0[out]")
                for mux in (pcm, "framecrc"):
                    left, right = (render_pcm_graph(exe, pcm, paths, channels, graph, mux, 4) for exe in (stock, vive))
                    for result in (left, right):
                        if result.returncode:
                            raise RuntimeError(f"{graph}: {result.stderr.decode()}")
                    if left.stdout != right.stdout or not right.stdout:
                        raise ValueError(f"{graph}: {mux} output differs")
                    if mux == pcm and left.stdout != reference[:length * width * channels]:
                        raise ValueError(f"{graph}: the forwarded reference samples changed")
                    baseline, seen = (REPORT.findall(r.stderr) for r in (left, right))
                    if seen != baseline or [(item[0], int(item[1])) for item in seen] != [
                        (label, i) for i in range(channels)
                    ]:
                        raise ValueError(f"{graph} ({kind}): reports differ: {baseline}, {seen}")
                    if kind == "noise" and not all(math.isfinite(float(x[2])) for x in seen):
                        raise ValueError(f"{graph}: missing finite measurement for independent noise")
                    if kind == "identity" and not all(float(x[2]) == math.inf for x in seen):
                        raise ValueError(f"{graph}: comparing an identical signal must give infinite quality")
                    pairs += 1
                    reports += len(seen)
            graph = f"[0:a][1:a]{name}[out]"
            left, right = (render_pcm_graph(exe, pcm, paths, channels, graph, pcm, 1, auto=False) for exe in (stock, vive))
            if not left.returncode or left.returncode != right.returncode or left.stdout or right.stdout:
                raise ValueError(f"{name}: packed format refusal differs")
            if any(b"formats" not in r.stderr for r in (left, right)):
                raise ValueError(f"{name}: unexpected refusal reason")
            refused += 1
    print(f"{pairs} identical PCM/FRAMECRC outputs, {reports} identical channel reports, {refused} format refusals")


def public_graphs(stock, vive, root):
    observer = build_driver(stock.resolve(), root / "quality-stats", "../audio_quality/check_stats.c",
                            (vive.resolve().parent / "link/libvive_audio_quality.a",))
    subprocess.run([observer], check=True)
    cases = []
    for name in ("asdr", "asisdr", "apsnr"):
        for fmt in ("fltp", "dblp"):
            for rounding in ("near", "up", "down", "zero"):
                cases.append((name, fmt, 2, "", 0, "native", rounding, "43:7", "29:5"))
            cases.append((name, fmt, 10, "enable=between(n,1,4)", 0, "native", "stream", "53:7", "90:9"))
            cases.append((name, fmt, 1, "", 0, "native", "stream", "0:4", "19:3"))

    outputs = []
    for build, tag in ((stock, "stock"), (vive, "vive")):
        args = [build_driver(build.resolve(), root / (tag + "-quality"))]
        for i, case in enumerate(cases):
            if i:
                args.append("--")
            args.extend(map(str, case))
        result = subprocess.run(args, capture_output=True)
        if result.returncode:
            raise RuntimeError(result.stderr.decode())
        outputs.append((result.stdout, REPORT.findall(result.stderr)))
    for trace, rows in outputs:
        if trace.count(b"eof ") != len(cases) or len(rows) != sum(c[2] for c in cases):
            raise ValueError("missing per-channel report or graph EOF")
    if outputs[0] != outputs[1]:
        left, right = outputs
        if left[0] != right[0]:
            raise ValueError("public graph frame payload, timing or delivery turn differs")
        raise ValueError(f"public graph metrics differ: {next((a, b) for a, b in zip(left[1], right[1]) if a != b)}")
    print(f"{len(cases)} matching public graphs, {len(outputs[0][1])} reports, matching frame and EOF turns")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        compare(args.stock.resolve(), args.vive.resolve(), Path(tmp))
        public_graphs(args.stock.resolve().parent, args.vive.resolve().parent, Path(tmp))
