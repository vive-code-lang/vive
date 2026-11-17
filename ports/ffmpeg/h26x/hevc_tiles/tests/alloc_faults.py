"""Compare each HEVC PPS tile allocation failure against the stock FFmpeg build."""
import argparse
from pathlib import Path
import subprocess

MAKEFILE = Path(__file__).with_suffix(".mk").resolve()


def observe(build):
    subprocess.run(["make", "-f", "Makefile", "-f", MAKEFILE, "hevc-tile-faults"], cwd=build, check=True)
    return subprocess.check_output([build / "hevc-tile-faults"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    args = parser.parse_args()
    stock = observe(args.stock.resolve())
    checked = observe(args.checked.resolve())
    if stock != checked:
        at = next((i for i, (x, y) in enumerate(zip(stock, checked)) if x != y),
                  min(len(stock), len(checked)))
        raise SystemExit(f"Allocation history differs at byte {at} (stock {len(stock)}, Surface {len(checked)}).")
    print(f"{len(stock)} bytes of allocation order, partial tables, Z-scan origins and releases matched")
