"""Compare the public parser lifetime and callback state with a stock FFmpeg build."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def probe(build, executable):
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk",
                    f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={build / 'libavcodec/libavcodec.a'}",
                    f"CHECK_OUT={executable}", executable], cwd=build, check=True)
    return subprocess.check_output([executable]).splitlines()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    with TemporaryDirectory(prefix="ffmpeg-parser-") as directory, ThreadPoolExecutor() as pool:
        jobs = [pool.submit(probe, path.resolve(), Path(directory) / name)
                for path, name in ((args.stock, "stock"), (args.candidate, "candidate"))]
        expected, observed = [job.result() for job in jobs]
        if expected != observed:
            from difflib import diff_bytes, unified_diff
            raise ValueError(b"\n".join(diff_bytes(unified_diff, expected, observed)).decode())
        life = sum(line.startswith(b"life ") for line in expected)
        packets = sum(line.startswith(b"result ") for line in expected)
        print(f"{life} lifecycle cases and {packets} public parser callback transitions matched")
