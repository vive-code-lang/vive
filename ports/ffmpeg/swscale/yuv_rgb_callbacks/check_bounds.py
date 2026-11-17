"""Compare protected raw slices with the visible bytes of a padded stock conversion."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from registered.check import probe


def check(stock, vive):
    frames = faults = 0
    for edge in ("source", "target"):
        for fmt in ("rgb24", "rgba", "argb", "rgb565", "gbrp", "monob" if edge == "source" else "bgr24"):
            for plane in range(3 if fmt == "gbrp" and edge == "target" else 1):
                for flipped in ("0", "1"):
                    args = (fmt, flipped, str(plane))
                    reference = subprocess.check_output([stock, edge, "0", *args])
                    native = subprocess.run([stock, edge, "1", *args], capture_output=True)
                    if native.returncode == 77:
                        faults += 1
                    elif native.returncode or native.stdout != reference:
                        raise ValueError((edge, args, "stock", native.returncode))
                    result = subprocess.check_output([vive, edge, "1", *args])
                    if result != reference:
                        raise ValueError((edge, args, "Vive differs from padded stock"))
                    frames += 1
    return {"guarded_slices": frames, "original_guard_page_faults": faults}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        stock, vive = (Path(directory) / arm for arm in ("stock", "vive"))
        probe(args.stock.resolve(), stock, args.cc, None, HERE / "guard.c", cflags=("-D_GNU_SOURCE",))
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve(), HERE / "guard.c", cflags=("-D_GNU_SOURCE",))
        print(json.dumps(check(stock, vive)))
