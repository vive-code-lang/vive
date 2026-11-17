"""Compare the registered 18-band FIR through FFmpeg and its public filter graph."""
import argparse
from pathlib import Path
import math
import struct
import subprocess
import tempfile


def fixture(count, channels, specials):
    pcm = bytearray()
    for i in range(count):
        for ch in range(channels):
            v = math.sin(i * .371 + ch) * .48 + math.cos(i * .011 - ch) * .29
            if i in (0, 8190, 8191, 16381):
                v = 1. if ch % 2 else -.75
            if specials and i == 211 + ch:
                pcm += struct.pack("<I", (0x7fc00315, 0xff800031, 0x7f800000, 0xff800000)[ch % 4])
            else:
                pcm += struct.pack("<f", v)
    return pcm


def run(exe, data, rate, channels, graph, mux, auto=True):
    args = [exe, "-nostdin", "-v", "error", "-filter_threads", "1"]
    if not auto:
        args += ["-noauto_conversion_filters"]
    return subprocess.run([*args, "-f", "f32le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f32le", "-f", mux, "pipe:1"], input=data, capture_output=True)


def check(stock, selected):
    samples = cases = frames = 0
    gains = ":".join(f"{i}b={((i*17)%29)/2.4:.7f}" for i in range(1, 19))
    for count, chans, rate, options, special in ((1, 1, 8000, "superequalizer", False),
              (217, 2, 8000, "superequalizer=1b=0:4b=3.7:10b=.0625", False),
              (8191, 1, 44100, "superequalizer", False),
              (8192, 2, 22050, "superequalizer=3b=2.7:15b=0", False),
              (16423, 2, 48000, "superequalizer=" + gains, False),
              (16439, 10, 96000, "superequalizer=2b=8:17b=17:18b=.75", True)):
        data = fixture(count, chans, special)
        graph = "aformat=sample_fmts=fltp,asetnsamples=n=431:p=0," + options
        for mux in ("f32le", "framecrc"):
            results = [run(exe, data, rate, chans, graph, mux) for exe in (stock, selected)]
            for r in results:
                if r.returncode:
                    raise RuntimeError(f"{graph}: {r.stderr.decode()}")
            a, b = (r.stdout for r in results)
            if a != b:
                at = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y), min(len(a),len(b)))
                raise ValueError(f"{rate} Hz {chans} ch {count} frames {options}, {mux}: differ at byte {at}, "
                                 f"{a[at:at+8].hex()}/{b[at:at+8].hex()}")
            if mux == "f32le":
                if len(a) != len(data):
                    raise ValueError("unexpected output length")
                samples += len(a) // 4
            else:
                records = sum(l.startswith(b"0,") for l in a.splitlines())
                if records != (count+8190)//8191:
                    raise ValueError(f"unexpected number of output frames: {records}")
                frames += records
            cases += 1
    for options, auto in (("superequalizer=3b=-1",True),("superequalizer",False)):
        rr=[run(exe,fixture(253,2,False),48000,2,options,"f32le",auto) for exe in (stock,selected)]
        if not rr[0].returncode or rr[0].returncode != rr[1].returncode or any(r.stdout for r in rr):
            raise ValueError(f"expected matching refusal: {options}, auto={auto}")
    print(f"superequalizer: {cases} exact PCM/framecrc outputs, {samples} samples, {frames} frames, 2 refusals")


def check_live(stock, selected):
    from upstream.api_client import build_test_client
    with tempfile.TemporaryDirectory() as tmp:
        outputs=[]
        for i,exe in enumerate((stock,selected)):
            client=build_test_client(exe.resolve().parent, Path(__file__).resolve().with_name("live.c"),Path(tmp)/str(i))
            outputs.append(subprocess.check_output([client]))
    if len(outputs[0]) != 4*2*4*8191 or outputs[0] != outputs[1]:
        at=next((i for i,(a,b) in enumerate(zip(*outputs)) if a!=b),None)
        raise ValueError(f"live graphs differ at byte {at}; counts {[len(out) for out in outputs]}")
    print("superequalizer: four rounding modes matched through retained input buffers, PTS/metadata and allocation refusal")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("selected",type=Path)
    p.add_argument("--native",action="store_true")
    args=p.parse_args();check(args.stock,args.selected)
    if args.native: check_live(args.stock,args.selected)
