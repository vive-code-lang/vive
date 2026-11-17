"""Exercise AVDictionary's public ABI, borrowed cursors and allocation failures."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
WRAPS = {
    "query_check": (),
    "bounds": ("av_strdup", "free"),
    "store_check": ("av_strdup", "av_mallocz", "av_realloc_array", "av_realloc", "free"),
    "text_check": ("av_get_token",),
    "custody": ("av_malloc", "av_realloc_array", "free"),
}


def client(name, build, avutil, archives, out, cc, sanitizer):
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitizer else []
    wraps = ["-Wl,--wrap=" + symbol for symbol in WRAPS[name]]
    subprocess.run([cc, "-O2", *flags, "-I", build, "-I", build / "src",
                    HERE / (name + ".c"), avutil, *archives, *wraps, "-lm", "-pthread",
                    "-o", out], check=True)
    return out


def check(args):
    work = args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    stock = args.stock.resolve()
    candidate = args.vive.resolve()
    avutil = args.avutil.resolve() if args.avutil else candidate / "libavutil/libavutil.a"
    items = list(WRAPS) if sys.platform.startswith("linux") else ["query_check"]
    for name in items:
        checked = client(name, candidate, avutil, args.library, work / ("checked-" + name),
                         args.cc, args.sanitize)
        if name == "custody":
            cases = [["shared", str(flag)] for flag in (0, 4, 8, 12)]
            cases += [["parse", str(part), str(large)] for part in range(3) for large in range(2)]
            cases += [["self"], ["copy-cap"], ["snapshot"], ["snapshot-alias"], ["snapshot-cap"]]
            for case in cases:
                subprocess.run([checked, *case], check=True)
            print(f"{len(cases)} checked ownership cases passed")
            continue
        control = client(name, stock, stock / "libavutil/libavutil.a", [], work / ("stock-" + name),
                         args.cc, args.sanitize)
        expected = subprocess.check_output([control])
        observed = subprocess.check_output([checked, *(["checked-cursors"] if name == "query_check" else [])])
        if expected != observed:
            raise RuntimeError(f"{name} differed from the stock public transcript")
        print(f"{name}: {len(observed)} bytes match")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--avutil", type=Path, help="replacement checked libavutil archive")
    p.add_argument("--library", type=Path, action="append", default=[], help="checked provider archive")
    p.add_argument("--cc", default="clang")
    p.add_argument("--sanitize", action="store_true")
    check(p.parse_args())
