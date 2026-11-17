"""Compare registered speech normalization periods, channel linking, commands and EOF."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile

from upstream.api_client import build_test_client

HERE = Path(__file__).resolve().parent


def pcm(width, channels, count, fixed=False):
    samples = []
    for n in range(count):
        for ch in range(channels):
            if fixed:
                v = .2 if n + 8 < count else -.2
            else:
                level = (.85, .02, .00002, .16, 0.)[((n // 251) + ch) % 5]
                v = level * math.sin((n + 17 * ch) / (5.3 + ch * 2))
                if 800 <= n < 1731:
                    v = .23 * (ch + 1)
            samples.append(v)
    return struct.pack(f"<{len(samples)}{'f' if width==4 else 'd'}", *samples)


def render(exe, width, channels, count, step, settings, mux, fixed=False, *, data=None, timeout=None):
    fmt, planar = ("f32le","fltp") if width == 4 else ("f64le","dblp")
    stages = [f"aformat={planar}", f"asetnsamples=n={step}:p=0", "asetpts=PTS+17", settings]
    return subprocess.run([exe, "-nostdin", "-hide_banner", "-nostats", "-v", "warning", "-filter_threads", "1",
                           "-copyts", "-f", fmt, "-ar", "8000", "-ac", str(channels), "-i", "pipe:0",
                           "-af", ",".join(stages), "-enc_time_base:a", "filter", "-c:a", "pcm_"+fmt,
                           "-f", mux, "pipe:1"], input=pcm(width,channels,count,fixed) if data is None else data, capture_output=True, timeout=timeout)


def check(stock, selected):
    setups = [
        (2,2581,71,"speechnorm",False),
        (2,2587,53,"speechnorm=link=1:channels=FL",False),
        (3,2281,103,"speechnorm=channels=FR:threshold=.2:invert=1:compression=4",False),
        (3,2103,61,"speechnorm=link=1:rms=.135:peak=.61:raise=.024:fall=.11",False),
        (1,1613,5,"speechnorm=threshold=.001:invert=1:expansion=6",False),
        (1,911,1,"speechnorm=link=1",True),
        (2,73,11,"speechnorm=enable='between(t,0.002,0.006)'",False),
        (2,2379,79,"asendcmd=c='0.09 speechnorm@S link 1;0.14 speechnorm@S threshold .15;"
                      "0.18 speechnorm@S enable 0;0.22 speechnorm@S enable 1;0.25 speechnorm@S link 0',"
                      "speechnorm@S=threshold=.03",False),
    ]
    rows = samples = streams = 0
    for width in (4,8):
        raw = "f32le" if width == 4 else "f64le"
        for channels,count,step,settings,fixed in setups:
            for mux in (raw,"framecrc"):
                runs = [render(exe,width,channels,count,step,settings,mux,fixed) for exe in (stock,selected)]
                for run in runs:
                    if run.returncode:
                        raise ValueError(f"{raw} {settings}: {run.returncode} {run.stderr[-1000:]!r}")
                a,b = (r.stdout for r in runs)
                if a != b:
                    diff = next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
                    raise ValueError(f"{raw} {mux} {settings} first differs at byte {diff} ({len(a)}/{len(b)})")
                if mux == raw:
                    if len(a)!=count * channels * width:
                        raise ValueError(f"{settings}: {len(a)} output bytes for {count} input frames")
                    samples += count * channels
                else:
                    rows += sum(line.startswith(b"0,") for line in a.splitlines())
                streams+=1
    for opt in ("peak=1.5","expansion=0.8","threshold=-1"):
        pair=[render(exe,4,1,31,11,"speechnorm="+opt,"f32le") for exe in (stock,selected)]
        if not pair[0].returncode or pair[0].returncode!=pair[1].returncode or any(r.stdout for r in pair):
            raise ValueError(f"{opt}: differing option refusal")
    # Stock does not advance either sign loop on NaN. The checked filter
    # consumes that sample and forwards its bits when the configured gain is one.
    for width, raw, fmt, nan in ((4, "f32le", "I", 0x7fc00a35), (8, "f64le", "Q", 0x7ff800000001a035)):
        scalar = "f" if width == 4 else "d"
        sign = 1 << (8 * width - 1)
        data = (struct.pack("<"+scalar,.125) + struct.pack("<"+fmt,nan) + struct.pack("<"+scalar,-.25) +
                struct.pack("<"+fmt,nan ^ sign) + struct.pack("<"+scalar,.5)) * 9
        command = "speechnorm=peak=1:expansion=1:compression=1:raise=0:fall=0"
        run = render(selected,width,1,len(data)//width,7,command,raw,data=data,timeout=10)
        if run.returncode or run.stdout != data:
            raise ValueError(f"{raw}: gain-one signed NaN sequence failed to progress unchanged")
    print(f"speechnorm: {streams} matching PCM/framecrc outputs, {samples} samples, {rows} frame records, three refused settings and two checked NaN streams")


def native(stock,selected):
    with tempfile.TemporaryDirectory() as tmp:
        observations=[]
        for exe in (stock,selected):
            probe=build_test_client(exe.resolve().parent,HERE/"live.c",Path(tmp)/"speech-graph")
            observations.append(subprocess.check_output([probe]))
    if not observations[0] or observations[0]!=observations[1]:
        a,b=(data.splitlines() for data in observations)
        i=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
        raise ValueError(f"public speech graph differs at {i}: {a[i:i+1]} / {b[i:i+1]}")
    print(f"speechnorm: {len(observations[0].splitlines())} matching held/writable graph records")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("selected",type=Path)
    p.add_argument("--native",action="store_true")
    args=p.parse_args()
    check(args.stock,args.selected)
    if args.native:
        native(args.stock,args.selected)
