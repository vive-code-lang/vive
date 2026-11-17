"""Compare packed dispatch, endian selection, slice delivery and bounded in-place expansion."""
import argparse
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from registered.check import probe, run


def frames():
    groups = (
        ("argb", "rgba", "bgra", "abgr"),
        ("ayuv", "vuya", "uyva", "vuyx"),
        ("rgb444le", "bgr555be", "rgb565le", "bgr565be", "rgb24", "bgr24", "argb", "rgba"),
        ("rgb48le", "bgr48be", "rgba64be", "bgra64le", "x2rgb10le", "x2bgr10le"),
    )
    for group in groups:
        for src, dst in product(group, repeat=2):
            if src == dst:
                continue
            for w, h, si, di, split, bottom, flags in (
                    (1, 1, 0, 0, 0, 0, 16), (17, 4, 1, 0, 2, 0, 16),
                    (32, 6, 0, 1, 2, 1, 16 | 0x80000)):
                yield src, dst, w, h, si, di, 12, split, bottom, w, h, flags


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        original, checked = Path(temp) / "stock", Path(temp) / "vive"
        for binary, build, link in ((original, args.stock, None), (checked, args.vive, args.link)):
            probe(build.resolve(), binary, args.cc, link.resolve() if link else None)
        result = run(original, checked, frames, backed=True)
        for binary, build, link in ((original, args.stock, None), (checked, args.vive, args.link)):
            probe(build.resolve(), binary, args.cc, link.resolve() if link else None, HERE / "edge.c")
        count = 0
        for cpu, src, sliced, offset in product(("0", "1"), ("rgb24", "rgb565le"), ("0", "1"), ("-1", "0", "1")):
            reference = subprocess.check_output([original, cpu, src, "padded", sliced, offset])
            converted = subprocess.check_output([checked, cpu, src, "tight", sliced, offset])
            if converted != reference:
                raise ValueError((cpu, src, sliced, offset, "in-place output differs"))
            count += 1
        result["guarded_aliased_expansions"] = count
        print(json.dumps(result))


if __name__ == "__main__":
    main()
