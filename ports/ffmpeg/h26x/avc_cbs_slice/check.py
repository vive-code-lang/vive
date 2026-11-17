"""Check AVC slice state, header writes, real registered rewrites and decoded frames."""
import argparse
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.avc_cbs.check import client
from h26x.avc_cbs_slice.build import ROOTS
from h26x.avc_cbs_slice.vectors import history
from h26x.cbs.check import remux


def check(stock, checked, samples, cc):
    tape, expected = history()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        results = []
        roots = {"vive_" + name for name in ROOTS}
        for build, selected in ((stock, False), (checked, True)):
            symbols = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h264.o"], text=True).split()
            if {x.lstrip("_") for x in symbols} & roots != (roots if selected else set()):
                raise ValueError(f"{build}: unexpected AVC slice imports")
            results.append(subprocess.check_output([client(build, work, cc)], input=tape))
        a, b = results
        if a != b:
            i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            raise ValueError(f"slice differs at {i}: {a[i-50:i+70]!r}, {b[i-50:i+70]!r}")
        seen = [(int(t), int(s)) for t, s in re.findall(rb"^read (\d+) (-?\d+) ", a, flags=re.M)]
        if len(seen) != len(expected):
            raise ValueError(f"incomplete slice records: {len(seen)} of {len(expected)}")
        for i, ((kind, status), (want, valid)) in enumerate(zip(seen, expected)):
            if kind != want or (valid is not None and (status >= 0) != valid):
                raise ValueError(f"record {i}: expected NAL {want}, valid {valid}; got {kind}, {status}")
        print(f"{len(seen)} NAL operations; {len(a)} bytes of field traces, state, errors and output match")
        for stem, filename in (("cabref3_sand_d", "CABREF3_Sand_D.264"),
                               ("camp_mot_mbaff_l30", "CAMP_MOT_MBAFF_L30.26l")):
            sample = samples / "h264-conformance" / filename
            opts = "h264_metadata=aud=insert:colour_primaries=9"
            plain, _ = remux(stock / "ffmpeg", "h264", sample, None)
            a, b = [remux(build / "ffmpeg", "h264", sample, opts)[0] for build in (stock, checked)]
            if not a or a != b or a == plain:
                raise ValueError(f"{filename}: changed stream differs from stock")
            path = work / (stem + ".264")
            path.write_bytes(b)
            x, y = [remux(build / "ffmpeg", "h264", path, "trace_headers", trace=True) for build in (stock, checked)]
            if x != y or not any(b"slice_type" in line for line in x[1]):
                raise ValueError(f"{filename}: slice trace differs")
            test = "h264-conformance-" + stem
            out = work / stem
            refs = out / "tests/data/fate"
            refs.mkdir(parents=True)
            subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + test, samples, "", checked,
                            shlex.join(["framecrc", "-i", str(path)])], cwd=out, check=True)
            if (refs / (test + ".rep")).read_text().split(":")[:2] != [test, "0"]:
                raise ValueError(f"{test}: missing FATE reference")
            print(f"{filename}: {len(a)} rewritten bytes, {len(x[1])} trace records and FATE frames match")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
