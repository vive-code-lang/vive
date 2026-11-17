"""Compare stream and program selection against an independently linked stock FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, output, objects):
    args = client_link(build)
    src = (build / "src").resolve()
    i = args.index("ffprobe_g")
    args[i:i + 1] = [output, "-std=c17", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                     HERE / "selection_probe.c", *objects]
    subprocess.run(args, cwd=build, check=True)
    return output


def check(stock, candidate, out, objects, samples):
    out.mkdir(exist_ok=True, parents=True)
    clients = [client(stock, out / "stock-selection", ()),
               client(stock if objects else candidate, out / "surface-selection", objects)]

    def compare(label, args):
        a, b = (subprocess.check_output([exe, *args]) for exe in clients)
        if a != b:
            for side, data in (("stock", a), ("surface", b)):
                (out / f"{side}-{label}.trace").write_bytes(data)
            at = next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))
            raise ValueError(f"{label} differs at byte {at}. Full traces are in {out}")
        return a

    history = compare("choices", ())
    (out / "choices.trace").write_bytes(history)
    lines = history.splitlines()
    if not (b"object refusal 0 0" in lines and b"member refusal 1 first=0 stable=1" in lines and
            any(row.startswith(b"vector refusal 0 ") and row.endswith(b" stable=1") for row in lines)):
        raise ValueError("stock did not reach all three allocation failures")
    defaults, best, members = (sum(row.startswith(tag) for row in lines) for tag in
                               (b"default ", b"best ", b"member "))
    print(f"{defaults} default choices, {best} best-stream queries with and without a decoder, "
          f"{members} program searches and three allocation failures matched")
    if samples:
        frames = 0
        files = ("mpegts/h264small.ts", "ogg/bear.ogv", "lossless-audio/inside.m4a", "mpegps/pcm_aud.mpg")
        for name in files:
            decoded = 0
            for kind in (0, 1):
                trace = compare(f"{Path(name).name}-{kind}", [samples / name, str(kind)])
                selected = int(next(row.split()[1] for row in trace.splitlines() if row.startswith(b"selected ")))
                if selected >= 0:
                    if b"\ndecoded " not in trace:
                        raise ValueError(f"stock selected stream {selected} from {name} but produced no frame")
                    decoded += 1
            if not decoded:
                raise ValueError(f"stock could not decode a selected stream in {name}")
            frames += decoded
        print(f"{len(files)} real files, {frames} selected decoders and their first frames matched byte for byte")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path)
    parser.add_argument("--object", type=Path, action="append", default=[])
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [obj.resolve() for obj in args.object], args.samples.resolve() if args.samples else None)
