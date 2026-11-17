"""Compare the public stream API against stock with an independent client."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def compile_client(target, source, library_paths, output, cc, client):
    flags = []
    for line in (target / "ffbuild/config.mak").read_text().splitlines():
        key, _, value = line.partition("=")
        if key in {"EXTRALIBS-swresample", "EXTRALIBS-avutil"}:
            flags.extend(shlex.split(value))
    subprocess.run([cc, "-std=c11", "-O2", "-I", target, "-I", source, client,
                    target / "libswresample/libswresample.a", target / "libavutil/libavutil.a",
                    *("-L" + str(path) for path in library_paths), *flags, "-o", output], check=True)
def clocks(executable):
    return [subprocess.check_output([executable, "clock"],
                                    env={**os.environ, "VIVE_SWR_TEST_ROUND": str(mode)})
            for mode in range(4)]


def compare(stock, vive, source, paths, cc):
    with tempfile.TemporaryDirectory() as temp:
        executable = Path(temp) / "stream-api"
        compile_client(stock, source, (), executable, cc, HERE / "stream_api.c")
        expected = subprocess.check_output([executable])
        stock_clocks = clocks(executable)
        compile_client(vive, source, paths, executable, cc, HERE / "stream_api.c")
        actual = subprocess.check_output([executable])
        for mode, (want, got) in enumerate(zip(stock_clocks, clocks(executable), strict=True)):
            if want != got:
                raise ValueError(f"public compensation clock differs in FP rounding mode {mode}")
        subprocess.run([executable, "unsupported-filter"], check=True)
        compile_client(vive, source, paths, executable, cc, HERE.parent / "api_check.c")
        # A stock x86 one-tap filter can advance past its last queued sample.
        # The checked controller must finish this call history without passing
        # that signed residual to a native memcpy.
        subprocess.run([executable, "overshoot", "8000", "0"], stdout=subprocess.DEVNULL, check=True)
    if actual != expected:
        position = next((at for at, (left, right) in enumerate(zip(expected, actual)) if left != right),
                        min(len(expected), len(actual)))
        raise ValueError(f"public stream API differs at byte {position}, sizes {len(expected)} and {len(actual)}")
    return {"sample_format_and_layout_cases": 576, "timestamp_modes": 3, "queue_formats": 2,
            "explicit_format_and_filter_cases": 11,
            "matching_transcript_bytes": len(actual)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--source", type=Path, required=True)
    p.add_argument("--link", type=Path, action="append", default=[])
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    print(compare(a.stock, a.vive, a.source, a.link, a.cc))
