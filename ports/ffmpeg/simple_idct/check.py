"""Compare every fixed IDCT export's modified coefficients and pixel storage to FFmpeg."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def probe(build, binary):
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk",
                    f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={build / 'libavcodec/libavcodec.a'}",
                    f"CHECK_OUT={binary}", binary], cwd=build, check=True)
    return subprocess.check_output([binary])


def compare(stock, candidate):
    with TemporaryDirectory(prefix="ffmpeg-fixed-idct-") as temp, ThreadPoolExecutor() as pool:
        work = Path(temp)
        a, b = [job.result() for job in [pool.submit(probe, stock, work/"stock"),
                                         pool.submit(probe, candidate, work/"candidate")]]
    labels = [f"{op}-{bits}" for bits in (8, 10, 12) for op in ("transform", "put", "add")]
    labels += ["studio-put", "dv-248", "wmv-84", "wmv-48", "wmv-44"]
    layouts = [1 if label.startswith("transform-") else 5 for label in labels]
    width = 320 + 384
    if a != b:
        index = next((n for n, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        record, offset = divmod(index, width)
        kind = 0
        while kind < len(labels) and record >= 48 * layouts[kind]:
            record -= 48 * layouts[kind]
            kind += 1
        if kind == len(labels):
            raise ValueError("candidate probe wrote extra output")
        seed, stride = divmod(record, layouts[kind])
        raise ValueError(f"{labels[kind]} seed {seed}, stride case {stride}, byte {offset} differed")
    cases = len(a) // width
    if len(a) != width * 48 * sum(layouts):
        raise ValueError(f"incomplete IDCT probe, {cases} records")
    print(f"{cases} direct transforms matched across {len(a)} coefficient, pixel and padding bytes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    a = p.parse_args()
    compare(a.stock.resolve(), a.candidate.resolve())
