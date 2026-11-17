"""Compare registered ShowVolume RGBA frames, timing and option refusals."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile


def samples(channels, count, pattern):
    result = bytearray()
    for i in range(count):
        for ch in range(channels):
            gain = (0, .005, 1.25, .19, .65, .00014)[(i//211 + ch) % 6]
            value = gain * math.sin((i + ch*7) / (4.25 + ch*2))
            if pattern == "impulse":
                value = (1.2 if i % (139 + 7*ch) == 0 else 0.)
            result.extend(struct.pack("<f", value))
    return result


def render(exe, data, rate, channels, partition, options, mux, *, layout=None, convert=True):
    graph = f"[0:a]aformat=fltp,asetnsamples=n={partition}:p=0,asetpts=PTS+1241,showvolume={options}[v]"
    input_layout = ["-ch_layout",layout] if layout else ["-ac",str(channels)]
    conversion = [] if convert else ["-noauto_conversion_filters"]
    return subprocess.run([exe, *conversion, "-v", "error", "-nostdin", "-nostats", "-filter_complex_threads", "1", "-copyts",
                           "-f", "f32le", "-ar", str(rate), *input_layout, "-i", "pipe:0", "-filter_complex",
                           graph, "-map", "[v]", "-c:v", "rawvideo", "-threads:v", "1", "-pix_fmt", "rgba",
                           "-fps_mode", "passthrough", "-enc_time_base:v", "filter", "-f", mux, "pipe:1"],
                          input=data, capture_output=True)


def compare(stock, selected):
    cases = (
        (8000, 2, 6131, 173, "w=187:h=19:b=2:dm=.16:s=2",187,40,"wave"),
        (11025, 3, 6571, 79, "w=117:h=16:r=30000/1001:o=v:m=r:ds=log:p=.52:dm=.08:s=3:dmc=cyan",50,117,"wave"),
        (44100, 1, 16203, 911, "w=80:h=1:m=r:ds=lin:f=0:t=1:v=1",80,1,"wave"),
        (8000, 6, 3611, 47, "w=101:h=12:b=0:o=v:dm=.24:f=1:c='0xff448833+CHANNEL*8':dmc=red",72,101,"impulse"),
        (16000, 2, 7921, 127, "w=156:h=8:t=1:v=1:f=.171:p=1:ds=log:s=5",156,17,"impulse"),
        (8000, 1, 3789, 317, "w=149:h=13:t=0:v=0:p=.4:dm=.04:c='if(gt(VOLUME,-20),0x77aa5599,0x44112233)'",
         149,13,"wave"),
    )
    streams = frames = 0
    for rate, channels, length, step, opts, w, h, pattern in cases:
        audio = samples(channels,length,pattern)
        for mux in ("rawvideo","framecrc"):
            pair = [render(exe,audio,rate,channels,step,opts,mux) for exe in (stock,selected)]
            for item in pair:
                if item.returncode:
                    raise ValueError(f"{opts} {mux} exit {item.returncode}: {item.stderr[-1000:]!r}")
            a,b = (item.stdout for item in pair)
            if a != b:
                at = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y),min(len(a),len(b)))
                detail = (f"frame {at//(w*h*4)}, pixel ({at//4%w},{at//4//w%h})"
                          if mux=="rawvideo" else f"byte {at}")
                raise ValueError(f"{opts} {mux} at {detail}: {a[at:at+4].hex()} / {b[at:at+4].hex()}")
            if mux=="rawvideo":
                if not a or len(a) % (w*h*4):
                    raise ValueError(f"{opts}: unexpected RGBA frame sizes ({len(a)}, {w}x{h})")
                frames += len(a)//(w*h*4)
            streams += 1
    for invalid in ("w=79", "h=0", "c=missing_function(PEAK)"):
        pair = [render(exe,samples(1,381,"wave"),8000,1,29,invalid,"rawvideo") for exe in (stock,selected)]
        if not pair[0].returncode or pair[0].returncode != pair[1].returncode or any(x.stdout for x in pair):
            raise ValueError(f"{invalid}: stock and selected refusals differ")
    options = "r=400000:dm=9000:w=80:h=3"
    limits = [render(exe,samples(1,1,"wave"),8000,1,1,options,"rawvideo") for exe in (stock,selected)]
    if not limits[0].returncode or limits[0].returncode != limits[1].returncode or any(x.stdout for x in limits):
        raise ValueError("unrepresentable persistent peak window refusal differs")
    # The last glyph of this four-character channel name crosses the bottom
    # of the visible portrait frame. Compare the complete visible image.
    audio = samples(1,797,"wave")
    opts = "w=81:h=13:o=v:t=1:v=0"
    runs = [render(exe,audio,8000,1,191,opts,"rawvideo",layout="LFE2") for exe in (stock,selected)]
    if any(run.returncode for run in runs) or not runs[0].stdout or runs[0].stdout != runs[1].stdout:
        raise ValueError("portrait meter differs at the clipped LFE2 channel label")
    refused = [render(exe,audio,8000,1,191,opts,"rawvideo",convert=False) for exe in (stock,selected)]
    if not refused[0].returncode or refused[0].returncode!=refused[1].returncode or any(r.stdout for r in refused):
        raise ValueError("unconverted packed audio format refusal differs")
    print(f"showvolume: {frames} matching RGBA frames, {streams} RGBA/framecrc streams, three invalid options, persistent-window refusal, clipped LFE2 text and packed-format refusal")


def compare_held(stock, selected):
    from upstream.api_client import build_test_client

    observed = []
    with tempfile.TemporaryDirectory() as scratch:
        for exe in (stock, selected):
            client = build_test_client(exe.resolve().parent, Path(__file__).with_name("held.c"), Path(scratch)/"volume")
            observed.append(subprocess.check_output([client]).splitlines())
    a,b = observed
    if not a or a != b:
        i = next((j for j,(x,y) in enumerate(zip(a,b)) if x!=y), min(len(a),len(b)))
        previous = next((row for row in reversed(a[:i+1]) if row.startswith(b"case ")), b"")
        raise ValueError(f"retained showvolume {previous!r}, record {i}: {a[i:i+1]} / {b[i:i+1]}")
    images = sum(not row.startswith(b"case ") for row in a)
    print(f"showvolume: {images} exact held-picture, input and timestamp observations across four rounding modes")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("selected",type=Path)
    p.add_argument("--native", action="store_true")
    args=p.parse_args()
    compare(args.stock,args.selected)
    if args.native:
        compare_held(args.stock,args.selected)
