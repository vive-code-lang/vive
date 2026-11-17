"""Compare Sorenson decoder setup, malformed packet recovery, discards and delayed output."""
import argparse
import errno
from concurrent.futures import ThreadPoolExecutor
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.native_probe import relink


def client(build, work, label, cc):
    program = work / label
    obj = work / (label + ".o")
    subprocess.run([cc, "-O2", "-I", build, "-I", build / "src", "-c", HERE / "check.c", "-o", obj], check=True)
    relink(build, obj, program, probe=True)
    return program


def check(stock, checked, samples, cc, without_zlib=False):
    modes = ("no-extradata", "hide-seqh", "large-seqh", "empty-seqh", "custom-size",
             "short-watermark", "bad-zlib", "flush", "drop-key", "bad-tag", "short-prefix",
             "long-slice", "short-body", "bad-kind", "media-key", "short-stop", "partial-copy")
    names = ("Vertical400kbit.sorenson3.mov", "svq3_watermark.mov", "svq3_decoding_regression.mov")
    cases = [(samples / "svq3" / n, mode, -16) for n in names for mode in modes]
    cases += [(samples / "svq3" / n, "clean", d) for n in names for d in (-16, 8, 32, 48)]
    with tempfile.TemporaryDirectory() as tmp:
        w = Path(tmp)
        programs = [client(b, w, name, cc) for b, name in ((stock, "stock"), (checked, "surface"))]

        if without_zlib:
            expected = f"open watermark {-errno.ENOSYS}"
            for program in programs:
                actual = subprocess.check_output([program, "watermark-setup"], text=True).strip()
                if actual != expected:
                    raise ValueError(f"{program} returned {actual}, expected {expected}")
            print("Both public decoders returned ENOSYS for the same watermark SEQH")
            return

        def run(case):
            data = [subprocess.check_output([p, *map(str, case)], text=True) for p in programs]
            if data[0] != data[1]:
                delta = unified_diff(data[0].splitlines(), data[1].splitlines(), "stock", "surface")
                raise ValueError(f"{case}\n" + "\n".join(delta))

        with ThreadPoolExecutor() as pool:
            list(pool.map(run, cases))
    print(f"{len(cases)} public SVQ3 decoder scenarios matched stock")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("samples", type=Path)
    p.add_argument("--cc", default="cc")
    p.add_argument("--without-zlib", action="store_true")
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc, a.without_zlib)
