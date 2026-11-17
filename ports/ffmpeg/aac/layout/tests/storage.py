"""Compare FFmpeg's AAC frame routing, fault recovery and trial-configuration ownership."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.native_probe import compile_unit, relink


def records(build, folder, flags):
    folder.mkdir()
    obj, exe = folder / "storage.o", folder / "storage"
    compile_unit(build, "libavcodec/aac/aacdec.c", HERE / "storage_client.c", obj, flags)
    relink(build, obj, exe, flags, probe=True)
    return subprocess.check_output([exe], text=True).splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitizers else []
    with TemporaryDirectory() as temp:
        out = Path(temp)
        original = records(args.stock.resolve(), out / "stock", flags)
        checked = records(args.candidate.resolve(), out / "checked", flags)
    if len(checked) != len(original):
        raise SystemExit(f"{len(original)} stock observations, {len(checked)} checked")
    for expected, actual in zip(original, checked):
        if actual != expected:
            raise SystemExit(f"stock   {expected}\nchecked {actual}")
    print(f"{sum(' result=' in item for item in checked)} storage states matched, {checked[-1]}")


if __name__ == "__main__":
    main()
