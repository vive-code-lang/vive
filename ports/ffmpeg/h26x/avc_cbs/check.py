"""Compare AVC coded-bitstream state, failure paths, registered filters and decoded FATE planes."""
import argparse
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.avc_cbs.build import ROOTS
from h26x.cbs.check import remux
from qoi_upstream_check import link_line


def client(build, directory, cc):
    obj, exe = directory / "probe.o", directory / build.name
    subprocess.run([cc, "-O2", "-std=c11", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [a for a in link_line(build) if not a.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def event(mode, kind=0, rbsp=b""):
    return struct.pack(">BBI", mode, kind, len(rbsp)) + rbsp


def history(sample):
    units = []
    for part in re.split(rb"\x00{2,}\x01", sample.read_bytes())[1:]:
        nal = part.rstrip(b"\0").replace(b"\x00\x00\x03", b"\x00\x00")
        if nal:
            units.append((nal[0] & 31, nal))
    sps = next(n for k, n in units if k == 7)
    pps = next(n for k, n in units if k == 8)
    k, picture = next((k, n) for k, n in units if k in (1, 5, 19))
    seed = event(0, 7, sps) + event(0, 8, pps)
    records = [event(1), *[event(0, t, n) for t, n in units[:25]], seed]
    for mode in (0, 2, 3, 5, 6):
        records += [event(mode, k, picture), event(0, 7, sps), event(0, 8, pps)]
    for code in range(32):
        for n in (0, 1, 2, 4):
            records.append(event(0, code, bytes((code, 0x80, 0x01, 0))[:n]))
        if code not in (1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19):
            records.append(event(4, code))
    for code, data in ((7, sps), (8, pps), (k, picture)):
        for n in range(min(48, len(data))):
            records += [seed, event(0, code, data[:n])]
    return b"".join(records)


def check(stock, checked, samples, cc):
    cases = (("aud_mw_e", "AUD_MW_E.264"), ("cabref3_sand_d", "CABREF3_Sand_D.264"),
             ("camp_mot_mbaff_l30", "CAMP_MOT_MBAFF_L30.26l"))
    for build, selected in ((stock, False), (checked, True)):
        symbols = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h264.o"], text=True).split()
        used = {s.lstrip("_") for s in symbols if s.lstrip("_").startswith("vive_avc_cbs_")}
        if used != ({"vive_" + n for n in ROOTS} if selected else set()):
            raise ValueError(f"{build}: unexpected AVC CBS imports {used}")
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        clients = [client(build, d, cc) for build in (stock, checked)]
        args = (("discard", ["discard"], b""), ("units", [], history(samples / "h264-conformance" / cases[0][1])))
        for name, flags, tape in args:
            a, b = (subprocess.check_output([exe, *flags], input=tape) for exe in clients)
            if not a or a != b:
                pos = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError(f"{name} differs at byte {pos} of {len(a)}, {len(b)}")
            if name == "units" and b"slice -1 " not in a:
                raise ValueError("missing refused slice observation")
            print(f"{name}: {len(a)} diagnostic, cursor, status, state and output bytes match")
        for stem, filename in cases:
            sample = samples / "h264-conformance" / filename
            a, b = [remux(build / "ffmpeg", "h264", sample, "h264_metadata=aud=insert")[0]
                    for build in (stock, checked)]
            if not a or a != b:
                raise ValueError(f"{filename}: rewritten H.264 stream differs")
            x, y = [remux(build / "ffmpeg", "h264", sample, "trace_headers", trace=True)
                    for build in (stock, checked)]
            if x != y or not any(b"slice_type" in line for line in x[1]):
                raise ValueError(f"{filename}: native field traces differ")
            name = "h264-conformance-" + stem
            for index, build in enumerate((stock, checked)):
                refs = d / str(index) / "tests/data/fate"
                refs.mkdir(parents=True, exist_ok=True)
                stream = d / str(index) / filename
                stream.write_bytes(a if index == 0 else b)
                subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + name, samples, "", build,
                                shlex.join(["framecrc", "-i", str(stream)])],
                               cwd=d / str(index), check=True)
                if (refs / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
                    raise ValueError(f"{name}: missing official FATE receipt")
            print(f"{filename}: {len(a)} rewritten bytes, {len(x[1])} trace records and official frame CRCs match")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
