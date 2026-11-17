"""Compare private HEVC transform-unit callbacks from matching FFmpeg builds."""
import argparse
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.decoder_probe import decoder_trace


def probe(build, out, checked=False):
    roots = ("vive_hevc_transform_unit",) if checked else ()
    return decoder_trace(build, HERE / "check.c", out, roots)


def check(stock, candidate):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        old = probe(stock, path / "stock")
        new = probe(candidate, path / "surface", checked=True)
        if len(new) != len(old) or not old:
            raise AssertionError(f"stock has {len(old)} transform units, Surface has {len(new)}")
        for before, after in zip(old, new):
            if before != after:
                raise AssertionError(f"stock   {before.decode()}\nSurface {after.decode()}")
        failures = sum(b"outside the valid range" in line for line in old)
        cross = sum(b" A(" in line for line in old)
        print(f"{len(old)} ordered callback traces and final states matched, "
              f"including {failures} rejected QP deltas and {cross} uncoded-chroma fills")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--checked", type=Path, required=True)
    args = p.parse_args()
    check(args.stock.resolve(), args.checked.resolve())
