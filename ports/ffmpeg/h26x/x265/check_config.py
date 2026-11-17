"""Compare FFmpeg's x265 initialization calls, parameter state and failure cleanup."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def replay(build, name, out):
    with (out / f"{name}-build.log").open("wb") as log:
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "config_test.mk", "x265-config-client"],
                       cwd=build, stdout=log, stderr=subprocess.STDOUT, check=True)
    result = subprocess.run([build / "x265-config-client"], cwd=out, capture_output=True, check=True)
    (out / f"{name}.out").write_bytes(result.stdout)
    (out / f"{name}.err").write_bytes(result.stderr)
    return result.stdout, result.stderr


def check(stock, checked, out):
    out.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor() as pool:
        control = pool.submit(replay, stock.resolve(), "stock", out)
        candidate = pool.submit(replay, checked.resolve(), "checked", out)
        expected, observed = control.result(), candidate.result()
    if expected != observed:
        raise ValueError(f"x265 initialization traces differ; inspect {out}")
    print(expected[0].splitlines()[-1].decode())
    print(f"{len(observed[0])} identical configuration trace bytes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("--out", required=True, type=Path)
    a = p.parse_args()
    check(a.stock, a.checked, a.out.resolve())
