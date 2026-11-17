"""Compare VVC syntax fields, traces and registered packet processing with upstream."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.cbs.check import remux
from h26x.vvc_cbs.check import compare, nals, program
from h26x.vvc_cbs_syntax.build import ROOTS
from h26x.tests.cbs_probe import compile_probe


def check(stock, checked, samples, cc):
    for build, active in ((stock, False), (checked, True)):
        obj = build / "libavcodec/cbs_h266.o"
        imported = {s.lstrip("_") for s in subprocess.check_output(["nm", "-u", obj], text=True).split()
                    if s.lstrip("_").startswith("vive_vvcsyn_")}
        if imported != ({"vive_" + r for r in ROOTS} if active else set()):
            raise ValueError(f"unexpected {obj} roots: {imported}")
    cases = ("vvc/Hierarchical.bit", "vvc/vvc_frames_with_ltr.vvc", "vvc-conformance/OPI_B_3.bit",
             "vvc-conformance/DCI_A_3.bit", "vvc-conformance/VPS_A_3.bit", "vvc-conformance/AUD_A_3.bit",
             "vvc/frame-packing-not-output.vvc")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        clients = [compile_probe(b, work, HERE / "probe.c", cc, "direct-" + b.name) for b in (stock, checked)]
        for mode in ("header", "profiles", "extension"):
            a, b = [subprocess.check_output([p, mode]) for p in clients]
            if not a or a != b:
                index = next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))
                raise ValueError(f"{mode} differs at byte {index} (stock {len(a)}, Surface {len(b)})")
            print(f"{mode}: {len(a)} field, cursor and result observation bytes match")
        regs = [program(b, work, cc) for b in (stock, checked)]
        for name in cases:
            sample = samples / name
            compare(regs, "units", nals(sample.read_bytes()))
            a, b = [remux(d / "ffmpeg", "vvc", sample, "trace_headers", trace=True) for d in (stock, checked)]
            if a != b or not a[1]:
                raise ValueError(f"VVC trace differs for {name}")
            print(f"{name}: {len(a[1])} trace records and complete unit reads/rewrites match")
    streams = [remux(d / "ffmpeg", "vvc", samples / cases[0], "vvc_metadata=aud=insert")[0]
               for d in (stock, checked)]
    plain = remux(stock / "ffmpeg", "vvc", samples / cases[0], None)[0]
    if plain == streams[0] or streams[0] != streams[1]:
        raise ValueError("VVC metadata edit differs or left the stream unchanged")
    print(f"{len(streams[0])} registered metadata output bytes match")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
