"""Compare asynchronous callback and pixel-buffer adoption histories on macOS."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def observe(build, output):
    make = (HERE.parent / "vt_bitstream/record_check.mk").read_text().replace("vt-record-check:", str(output) + ":")
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", "-", str(output),
                    f"VT_SOURCE={HERE / 'check.c'}"], cwd=build, input=make, text=True, check=True)
    return subprocess.check_output([output]).splitlines()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        a, b = [observe(build, Path(tmp) / name) for build, name in ((args.stock,"stock"),(args.checked,"checked"))]
    if a != b:
        raise ValueError(next(((x,y) for x,y in zip(a,b) if x != y), (len(a),len(b))))
    print(f"Matched {sum(l.startswith(b'cb ') for l in a)} asynchronous callbacks and "
          f"{sum(l.startswith(b'pic ') for l in a)} pixel adoption, resize, allocator and display histories.")
