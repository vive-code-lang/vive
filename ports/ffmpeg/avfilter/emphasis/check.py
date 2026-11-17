"""Compare all registered emphasis curves and their recursive state against stock FFmpeg."""
import argparse
import math
from pathlib import Path
import struct
import subprocess

CURVES = ("col", "emi", "bsi", "riaa", "cd", "50fm", "75fm", "50kf", "75kf")


def run(exe, data, channels, rate, graph, fmt, *, shared=False, strict=False, source="f64le"):
    args = [exe, "-nostdin", "-v", "error", "-filter_threads", "4", "-filter_complex_threads", "4"]
    if strict:
        args.append("-noauto_conversion_filters")
    args += ["-f", source, "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0"]
    if shared:
        frame, tail = graph.split(",", 1)
        args += ["-filter_complex", frame + ",asplit[main][other];[main]" + tail + "[out];[other]anullsink", "-map", "[out]"]
    else:
        args += ["-af", graph]
    return subprocess.run([*args, "-c:a", "pcm_f64le", "-f", fmt, "pipe:1"], input=data, capture_output=True)


def check(stock, selected):
    outputs = records = 0
    def matched(data, channels, rate, graph, fmt="f64le", shared=False):
        nonlocal outputs
        a, b = (run(e, data, channels, rate, graph, fmt, shared=shared) for e in (stock, selected))
        if a.returncode or b.returncode:
            raise ValueError(f"{graph}: {a.stderr.decode()} {b.stderr.decode()}")
        if a.stdout != b.stdout:
            n = next((i for i,(x,y) in enumerate(zip(a.stdout,b.stdout)) if x!=y), min(len(a.stdout),len(b.stdout)))
            raise ValueError(f"{graph}, {rate}, {fmt}: difference at byte {n}")
        if fmt == "f64le" and len(data) != len(b.stdout):
            raise ValueError(f"{graph}: incomplete PCM")
        outputs += 1
        return b.stdout

    for index, curve in enumerate(CURVES):
        for mode in ("production", "reproduction"):
            channels = (1,2,6)[index % 3]
            rate = (32000,44100,48000,96000)[(index + (mode == "production")) % 4]
            size = (1,17,67)[index % 3]
            data = b"".join(struct.pack("<d", math.sin(n*(.078+ch*.063))+.23*(n%5==0)+.013*ch)
                            for n in range(193) for ch in range(channels))
            graph = f"asetnsamples=n={size}:p=0,aemphasis=type={curve}:mode={mode}:level_in=.875:level_out=.37"
            for fmt in ("f64le","framecrc"):
                value = matched(data,channels,rate,graph,fmt,shared=(mode=="production"))
                if fmt == "framecrc":
                    rows = sum(line.startswith(b"0,") for line in value.splitlines())
                    if rows != (193 + size - 1)//size:
                        raise ValueError(f"{graph}: unexpected frame boundaries")
                    records += rows
                elif value == data:
                    raise ValueError(f"{graph}: unfiltered PCM")
    data = b"".join(struct.pack("<dd",math.sin(n*.3),math.cos(n*.17)) for n in range(1152))
    controls = (("riaa", "asetnsamples=n=13:p=0,asendcmd=c='0.003 aemphasis type 75kf;0.009 aemphasis mode production;0.017 aemphasis level_out 0.75',aemphasis=type=riaa"),
                ("50kf", "asetnsamples=n=31:p=0,aemphasis=type=50kf:enable='not(between(n,3,9))'"))
    for initial, graph in controls:
        output = matched(data,2,44100,graph)
        baseline = run(stock,data,2,44100,"aemphasis=type="+initial,"f64le")
        if baseline.returncode or baseline.stdout == output:
            raise ValueError(f"{graph}: stock control had no effect")
    edge = (0, 0x8000000000000000, 1, 0x8000000000000001, 0x7ff0000000000000,
            0xfff0000000000000, 0x7ff800000000000a, 0xfff0000000000015)
    # Use a fresh recursive state per exceptional value.
    special = b"".join(struct.pack("<Q", value if n==1 else (edge[(ch+3)%len(edge)] if n==2 else 0))
                       for n in range(8) for ch,value in enumerate(edge))
    for curve in ("riaa","75kf"):
        matched(special,8,48000,f"asetnsamples=n=1:p=0,aemphasis=type={curve}")
    for graph, strict in (("aemphasis=type=9",False),("aemphasis=level_in=-1",False),("aemphasis",True)):
        a,b = (run(e,bytes(256),2,48000,graph,"f64le",strict=strict,source="f32le") for e in (stock,selected))
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{graph}: mismatched refusal")
    print(f"{outputs} byte-identical outputs, {records} matching frame records, 3 matching refusals")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("selected",type=Path)
    args = p.parse_args()
    check(args.stock,args.selected)
