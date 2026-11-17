"""Compare a protected full inverse MDCT with stock's selected half transform."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def build_client(build, output, link):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    command = [config["CC"], "-O2", "-D_GNU_SOURCE", "-I", build, "-I", (build / "src").resolve(),
               HERE / "full_imdct_probe.c", build / "libavutil/libavutil.a"]
    if link:
        command += ["-L", link]
    subprocess.run([*command, *shlex.split(config["EXTRALIBS-avutil"]), "-o", output], check=True)


def compare(stock, vive, case):
    args = list(map(str, case))
    expected = subprocess.check_output([stock, *args, "1"])
    actual = subprocess.check_output([vive, *args, "0"])
    if actual != expected:
        raise ValueError(f"full inverse differs from stock half transform {case}")
    original = subprocess.run([stock, *args, "0"], capture_output=True)
    if original.returncode == 0:
        return "stock_exact" if original.stdout == expected else "stock_wrong_output"
    if original.returncode in (4, 77, 78):
        return {4: "stock_changed_padding", 77: "stock_guard_page", 78: "stock_other_fault"}[original.returncode]
    raise subprocess.CalledProcessError(original.returncode, original.args)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-full-imdct-") as tmp:
        stock, vive = (Path(tmp) / arm for arm in ("stock", "vive"))
        build_client(args.stock.resolve(), stock, None)
        build_client(args.vive.resolve(), vive, args.link)
        cases = product((1, 3, 5), (4, 6, 10, 14, 16, 18, 30, 32), (1, 2, 3, 5), (0, 1))
        with ThreadPoolExecutor() as pool:
            results = Counter(pool.map(lambda case: compare(stock, vive, case), cases))
        print(json.dumps({"checked_exact": sum(results.values()), **results}))
