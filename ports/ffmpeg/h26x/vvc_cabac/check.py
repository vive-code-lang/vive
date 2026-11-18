"""Check VVC CABAC context initialization, syntax bins, state and reviewed decoder frames."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.hevc_cbs.check import compile_options
from h26x.tests.vvc_conformance import decoded_references, streams
from upstream.avcodec_client import compile_client


def compare_streams(stock, checked, samples):
    passed = frames = 0
    refused = []
    for stream in streams(samples):
        args = ["-nostdin","-v","error","-xerror","-cpuflags","0","-threads","1","-f","vvc","-i",stream,
                "-map","0:v:0","-noautoscale","-fps_mode","passthrough","-c:v","rawvideo","-f","framecrc","pipe:1"]
        a, b = (subprocess.run([folder / "ffmpeg", *args], capture_output=True) for folder in (stock, checked))
        if (a.returncode,a.stdout) != (b.returncode,b.stdout):
            raise ValueError(f"{stream.name}: full decoding status or output frames differ ({a.returncode}, {b.returncode})")
        if b.returncode:
            refused.append(stream.name)
        else:
            passed += 1
        frames += sum(line[:1].isdigit() for line in b.stdout.splitlines())
    print(f"{passed} complete stock/Surface stream decodes, {frames} identical frame records including partial outputs")
    if refused:
        print("Matching native refusals: " + ", ".join(refused))


def check(stock, checked, samples, cc, whole_corpus=False):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        output = []
        for name, build in (("stock",stock),("surface",checked)):
            client = compile_client(build, HERE / "probe.c", work / name, cc=cc,
                                    flags=("-O2","-DHAVE_AV_CONFIG_H",*compile_options(build)))
            output.append(subprocess.check_output([client]))
        a, b = output
        if not a or a != b:
            k = next((i for i, (x,y) in enumerate(zip(a,b)) if x != y), min(len(a),len(b)))
            raise ValueError(f"CABAC value, cursor or context state differs at byte {k}: {a[k:k+45]!r} vs {b[k:k+45]!r}")
        print(f"{a.count(b'start ')} seeded CABAC histories, {a.count(b'split ')} partition choices and "
              f"{len(a):,} identical syntax and probability-state bytes")
        decoded_references(checked, samples, work)
        if whole_corpus:
            compare_streams(stock, checked, samples)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock","checked","samples"):
        p.add_argument(name,type=Path)
    p.add_argument("--cc",default="cc")
    p.add_argument("--whole-corpus",action="store_true",help="compare all installed VVC streams, including native refusals")
    args = p.parse_args()
    check(args.stock.resolve(),args.checked.resolve(),args.samples.resolve(),args.cc,args.whole_corpus)
