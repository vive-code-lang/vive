"""Compare AVC syntax cursors, restricted NAL masks and registered auxiliary NAL round trips."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.avc_cbs.check import client as unit_client, event
from h26x.avc_cbs_syntax.build import ROOTS
from h26x.cbs.check import remux
from qoi_upstream_check import link_line


def private_probe(build, directory, cc):
    opts = next(line.partition("=")[2] for line in (build / "ffbuild/config.mak").read_text().splitlines()
                if line.startswith("FFMPEG_CONFIGURATION="))
    flags = [word for opt in shlex.split(opts) if opt.startswith("--extra-cflags=")
             for word in shlex.split(opt.partition("=")[2])]
    exe, obj = directory / "syntax", directory / "syntax.o"
    subprocess.run([cc, "-O2", "-std=c11", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    *flags, "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [a for a in link_line(build) if not a.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return subprocess.check_output([exe])


def check(stock, checked, samples, cc):
    for build, select in ((stock, False), (checked, True)):
        imports = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h264.o"], text=True).split()
        expected = {"vive_" + name for name in ROOTS}
        roots = {w.lstrip("_") for w in imports} & expected
        if roots != (expected if select else set()):
            raise ValueError(f"unexpected AVC syntax roots in {build}: {roots}")
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        a, b = (private_probe(build, d, cc) for build in (stock, checked))
        if not a or a != b:
            raise ValueError("private AVC syntax read or write differs")
        print(f"{len(a)} NAL header, bit-limit, unsupported extension and trailing-bit observations match (bytes)")
        cases = []
        for kind in (6, 9, 10, 11, 12):
            for size in range(9):
                for suffix in (b"", b"\x80", b"\x81", b"\x30"):
                    cases.append(event(0, kind, bytes([kind]) + bytes([0xff]) * size + suffix))
        tape = b"".join(cases)
        a, b = (subprocess.check_output([unit_client(build, d, cc)], input=tape) for build in (stock, checked))
        if not a or a != b:
            raise ValueError("registered AVC auxiliary read/write field order, diagnostics or bytes differ")
        print(f"{len(cases)} auxiliary NALs and {len(a)} bytes of registered read/write/trace observations match")
        src = samples / "h264-conformance/AUD_MW_E.264"
        a, b = (remux(build / "ffmpeg", "h264", src, "h264_metadata=aud=remove")[0] for build in (stock, checked))
        original, _ = remux(stock / "ffmpeg", "h264", src, None)
        if not a or a != b or a == original:
            raise ValueError("H.264 metadata did not match a changed stock output")
        for side, build in enumerate((stock, checked)):
            local = d / str(side)
            reports = local / "tests/data/fate"
            reports.mkdir(parents=True)
            stream = local / "rewritten.264"
            stream.write_bytes(a if side == 0 else b)
            name = "h264-conformance-aud_mw_e"
            subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + name, samples, "", build,
                            shlex.join(["framecrc", "-i", str(stream)])], cwd=local, check=True)
            if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
                raise ValueError("missing official FATE report")
        print(f"{len(a)} rewritten bytes and decoded upstream FATE frame CRCs match")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for n in ("stock", "checked", "samples"):
        p.add_argument(n, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
