"""Compare complete AltiVec and VSX output rows, including displaced stores."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from swscale.registered.check import probe


def compare(left, right, mask):
    a, b = (subprocess.check_output([path, str(mask)]) for path in (left, right))
    span = 5 * 4 + 400
    if len(a) != len(b) or len(a) % span:
        raise ValueError("output row counts differ")
    for at in range(0, len(a), span):
        if a[at:at+span] != b[at:at+span]:
            i = next(i for i in range(span) if a[at+i] != b[at+i])
            raise ValueError(f"CPU {mask}, format, input offset, width, dst offset, mode {struct.unpack_from('=5I', a, at)} "
                             f"byte {i-20}: stock {a[at+i]}, Surface {b[at+i]}")
    return len(a) // span


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "vive", "link"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory() as d:
        a,b = (Path(d) / name for name in ("stock", "candidate"))
        probe(args.stock.resolve(), a, args.cc, None, source=HERE / "probe.c")
        probe(args.vive.resolve(), b, args.cc, args.link.resolve(), source=HERE / "probe.c")
        print({policy: compare(a,b,mask) for policy,mask in (("scalar",0),("native",1),("AltiVec",2),("VSX",3))})
