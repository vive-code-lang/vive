"""Compare registered dynamic normalization PCM, timing, live options and refusals."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile

from upstream.api_client import build_test_client


def waveform(channels, count, pattern):
    if pattern == "mixed_nan":
        size = channels * count
        pcm = bytearray(struct.pack(f"<{size}d", *(((i % 19) - 9) / 17 for i in range(size))))
        payloads = (0x7ff8000000000037, 0xfff8000000000042, 0x7ff0000000000014)
        for i in range(3, size, 11):
            struct.pack_into("<Q", pcm, 8 * i, payloads[(i // 11) % len(payloads)])
        return bytes(pcm)
    values = []
    for i in range(count):
        for channel in range(channels):
            block = (i // 217 + channel) % 7
            gain = (0, .006, .49, .08, 1.14, .2, .35)[block]
            if pattern == "impulse":
                sample = (1 if i % (133 + channel) == 0 else 0) * (1 if channel & 1 else -1)
            elif pattern == "silence":
                sample = 0
            else:
                sample = gain * math.sin(i / (2.7 + channel)) + .021 * (channel + 1) * (block - 2)
            values.append(sample)
    return struct.pack(f"<{len(values)}d", *values)


def command(exe, data, *, channels, rate, step, stages, mux, threads=1, shared=False):
    source = f"aformat=dblp,asetnsamples=n={step}:p=0,asetpts=PTS+47"
    if shared:
        graph = ["-filter_complex_threads", str(threads), "-filter_complex",
                 f"[0:a]{source},asplit[a][ref];[ref]anullsink;[a]{stages}[out]", "-map", "[out]"]
    else:
        graph = ["-af", source + "," + stages]
    return subprocess.run([exe, "-nostdin", "-hide_banner", "-v", "warning", "-nostats", "-filter_threads",
                           str(threads), "-copyts", "-f", "f64le", "-ar", str(rate), "-ac", str(channels),
                           "-i", "pipe:0", *graph, "-enc_time_base:a", "filter", "-c:a", "pcm_f64le",
                           "-f", mux, "pipe:1"], input=data, capture_output=True)


def check(stock, candidate):
    cases = (
        ("default short tail",1,8000,23,217,"dynaudnorm","wave",1,False),
        ("small gaussian",2,8000,31,4127,"dynaudnorm=f=10:g=3","wave",1,False),
        ("DC and RMS",2,8000,77,4077,"dynaudnorm=f=31:g=7:c=1:r=.13:s=4:t=.06","wave",1,False),
        ("mixed NaN payloads",1,8000,37,1803,"dynaudnorm=f=10:g=3:r=.12:c=1","mixed_nan",1,False),
        ("uncoupled",3,11025,103,4571,"dynaudnorm=f=20:g=5:n=0:r=.25:s=7:c=1","wave",3,False),
        ("overlap",2,8000,61,4135,"dynaudnorm=f=20:g=9:o=.25:r=.16:c=1","wave",2,False),
        ("dense overlap",1,8000,17,1341,"dynaudnorm=f=11:g=3:o=.875:b=1:s=16:t=.005","impulse",1,False),
        ("zero",2,48000,31,311,"dynaudnorm=f=11:g=17:b=1:c=1","silence",1,False),
        ("channels",3,8000,61,8319,"dynaudnorm=f=10:g=15:channels=FR:n=0:c=1:o=.5:s=3","wave",3,True),
        ("expression",2,8000,81,3981,"dynaudnorm=f=10:g=5:n=0:curve='max(.04,p*.7+ch*.03+t*.02+sn/sr*.01)'","wave",2,False),
        ("conditional timeline",2,8000,43,3761,"dynaudnorm=f=10:g=5:c=1:enable='between(t,.09,.27)'","wave",1,True),
        ("live options",2,8000,77,5329,
         "asendcmd=c='0.13 dynaudnorm@A g 9;0.24 dynaudnorm@A g 3;0.30 dynaudnorm@A p .71;"
         "0.35 dynaudnorm@A h FR;0.4 dynaudnorm@A n 0',dynaudnorm@A=f=10:g=5:r=.12","wave",1,False),
        ("changing hop",2,8000,73,3499,
         "asendcmd=c='0.12 dynaudnorm@A f 15;0.19 dynaudnorm@A o .75;0.25 dynaudnorm@A f 22',"
         "dynaudnorm@A=f=40:g=7:o=.5","wave",2,False),
        ("empty",1,8000,11,0,"dynaudnorm=f=10:g=3","silence",1,False),
    )
    streams = samples = clocks = 0
    for name, channels, rate, step, count, stages, pattern, threads, shared in cases:
        data = waveform(channels, count, pattern)
        options = dict(channels=channels, rate=rate, step=step, stages=stages, threads=threads, shared=shared)
        for mux in ("f64le", "framecrc"):
            output = [command(exe, data, mux=mux, **options) for exe in (stock, candidate)]
            for run in output:
                if run.returncode:
                    raise ValueError(f"{name} {mux}: exit {run.returncode}: {run.stderr[-1200:]!r}")
            a, b = (run.stdout for run in output)
            if a != b:
                i = next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
                detail = ""
                if mux=="f64le" and i+8 <= min(len(a),len(b)):
                    at = i & ~7
                    detail = f", sample {at//8}: {a[at:at+8].hex()} / {b[at:at+8].hex()}"
                raise ValueError(f"{name} {mux}: byte {i}, lengths {len(a)} / {len(b)}{detail}")
            if mux == "f64le":
                if len(a) != len(data):
                    raise ValueError(f"{name}: {len(a)//8} output samples for {len(data)//8} input samples")
                samples += len(a) // 8
            else:
                clocks += sum(line.startswith(b"0,") for line in a.splitlines())
            streams += 1
    data = waveform(2, 3851, "wave")
    fixed = "dynaudnorm=f=80:g=5:o=.5:r=.11"
    grow = "asendcmd=c='0 dynaudnorm@A f 80',dynaudnorm@A=f=10:g=5:o=.5:r=.11"
    for mux in ("f64le","framecrc"):
        opts = dict(channels=2,rate=8000,step=71,mux=mux)
        reference, changed = (command(exe,data,stages=stages,**opts)
                              for exe,stages in ((stock,fixed),(candidate,grow)))
        if reference.returncode or changed.returncode or reference.stdout != changed.stdout:
            raise ValueError(f"growing the live overlap buffer differs from a preallocated stock filter ({mux})")
    for value in ("f=1", "o=1.1", "curve=unknown_function(p)"):
        out = [command(exe, waveform(1,81,"wave"), channels=1, rate=8000, step=40,
                       stages="dynaudnorm="+value, mux="f64le") for exe in (stock,candidate)]
        if not out[0].returncode or out[1].returncode != out[0].returncode or any(run.stdout for run in out):
            raise ValueError(f"{value}: config refusal differs")
    print(f"dynaudnorm: {streams} matching PCM/framecrc outputs, {samples} samples, {clocks} frame records, three refused settings")


def native(stock, candidate):
    observations = []
    with tempfile.TemporaryDirectory() as tmp:
        for exe in (stock, candidate):
            probe = build_test_client(exe.resolve().parent, Path(__file__).with_name("live.c"), Path(tmp)/"dynamic-graph")
            observations.append(subprocess.check_output([probe]).splitlines())
    a,b = observations
    if not a or a != b:
        i = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y),min(len(a),len(b)))
        raise ValueError(f"live graph differs on record {i}: {a[i:i+1]} / {b[i:i+1]}")
    print(f"dynaudnorm: {len(a)} matching held/writable graph records across four rounding modes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--native",action="store_true")
    opts = parser.parse_args()
    check(opts.stock, opts.selected)
    if opts.native:
        native(opts.stock, opts.selected)
