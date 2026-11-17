"""Compare aeval and aevalsrc sample data, clocks and refusals with FFmpeg 8.1.1."""
import argparse
import math
from pathlib import Path
import struct
import subprocess


def sources():
    return (
        ("aevalsrc=exprs='sin(2*PI*321*t)+n/400':s=8000:n=7:d=0.011375", 1, 91, None),
        ("aevalsrc=exprs='|ch+1||ch+2|':s=8000:n=9:d=0.011375", 2, 91, None),
        ("aevalsrc=exprs='st(0,ld(0)+1)':c=stereo:s=8000:n=5:d=0.011375", 2, 91, None),
        ("aevalsrc=exprs='isnan(nb_in_channels)+nb_out_channels+s/8000+t':c=7.1.2:s=8000:n=13:d=0.011375", 10, 91, None),
        ("aevalsrc=exprs='n+1':s=11:n=3:d=0.227273", 1, 3, None),
        ("aevalsrc=exprs='0.25':s=8000:n=0:d=0.01", 1, 0, None),
        ("aevalsrc=exprs='0':s=2147483647:d=5000000000:n=17", 1, 0, 2),
        ("aevalsrc=exprs='n':s=22050:n=13", 1, 39, 3),
    )


def data(channels):
    return b"".join(struct.pack("<d", i / 16 + c / 8 - 2.125)
                    for i in range(91) for c in range(channels))


def render(exe, graph, in_channels, dest, limit):
    common = [exe, "-nostdin", "-v", "error", "-filter_threads", "1", "-filter_complex_threads", "1"]
    if in_channels:
        common += ["-f", "f64le", "-ar", "8000", "-ac", str(in_channels), "-i", "pipe:0", "-af", graph]
    else:
        common += ["-filter_complex", graph + "[out]", "-map", "[out]"]
    if limit is not None:
        common += ["-frames:a", str(limit)]
    return subprocess.run([*common, "-c:a", "pcm_f64le", "-f", dest, "pipe:1"],
                          input=data(in_channels) if in_channels else None, capture_output=True)


def check(stock, selected):
    graphs = [(s, 0, c, n, limit) for s, c, n, limit in sources()]
    for n_in, n_out, size, expression in (
            (2, 2, 7, "aeval=exprs='val(1)|val(0)'"),
            (2, 1, 13, "aeval=exprs='val(1)+0.5*val(0)':c=mono"),
            (10, 2, 16, "aeval=exprs='val(100)|val(0.9)':c=stereo"),
            (2, 2, 5, "aeval=exprs='st(0,ld(0)+1)+ch+n':c=same"),
            (1, 2, 9, "aeval=exprs='s/8000+t+nb_in_channels+nb_out_channels':c=stereo"),
            (2, 2, 7, "aeval=exprs='val(0)':c=same:enable='not(between(n,2,4))'"),
            (2, 1, 7, "asetpts=PTS+4,aeval=exprs='t'"),
            (2, 1, 7, "asetpts=NAN,aeval=exprs='isnan(t)'")):
        graphs.append((f"asetnsamples=n={size}:p=0,{expression}", n_in, n_out, 91, None))
    records = pairs = 0
    for graph, n_in, n_out, n, limit in graphs:
        for dest in ("f64le", "framecrc"):
            a, b = (render(exe, graph, n_in, dest, limit) for exe in (stock, selected))
            for run in (a, b):
                if run.returncode:
                    raise RuntimeError(f"{graph}: exit {run.returncode}, {run.stderr.decode()}")
            if a.stdout != b.stdout:
                pos = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y),
                           min(len(a.stdout), len(b.stdout)))
                raise ValueError(f"{graph}, {dest}: difference at byte {pos}")
            if dest == "f64le" and len(a.stdout) != n * n_out * 8:
                raise ValueError(f"{graph}: expected {n} samples on {n_out} channels, got {len(a.stdout)} bytes")
            if dest == "framecrc":
                records += sum(line.startswith(b"0,") for line in a.stdout.splitlines())
            pairs += 1
    for graph, channels in (("aevalsrc=exprs='foo(1)'", 0), ("aevalsrc=exprs='val(0)'", 0),
                            ("aevalsrc=exprs='1|2':c=mono", 0), ("aevalsrc=exprs='':c=stereo", 0),
                            ("aevalsrc=exprs='n':s=bogus", 0), ("aeval=exprs='1|2|3':c=same", 2),
                            ("aeval=exprs='foo(n)'", 1)):
        a, b = (render(exe, graph, channels, "f64le", 1) for exe in (stock, selected))
        if not a.returncode or b.returncode != a.returncode or b.stdout != a.stdout:
            raise ValueError(f"{graph}: refused graph differs")
    negative = render(selected, "aeval=exprs='val(-1)'", 1, "f64le", None)
    negative.check_returncode()
    if len(negative.stdout) != 91 * 8 or not all(math.isnan(x[0]) for x in struct.iter_unpack("<d", negative.stdout)):
        raise ValueError("negative channel index must not read outside the input channel array")
    empty = render(selected, "aevalsrc=exprs='||':c=stereo", 0, "f64le", 1)
    if empty.returncode != 234 or empty.stdout:
        raise ValueError("an empty expression list must refuse the graph with EINVAL")
    print(f"{pairs} identical PCM/FRAMECRC outputs, {records} matching frame records, "
          "7 option refusals, negative channel access returned NaN, empty token list returned EINVAL")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("stock", type=Path)
    args.add_argument("selected", type=Path)
    opts = args.parse_args()
    check(opts.stock, opts.selected)
