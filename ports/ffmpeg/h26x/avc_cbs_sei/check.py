"""Compare all registered AVC-specific SEI callbacks, changed streams and upstream FATE."""
import argparse
from concurrent.futures import ThreadPoolExecutor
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
from h26x.avc_cbs_sei.build import ROOTS
from h26x.avc_cbs_sei.vectors import records
from h26x.cbs.check import remux
from cbs.sei_messages.check import native_fix, roots as message_roots
from qoi_upstream_check import link_line


def client(build, directory, cc):
    obj, exe = directory / "probe.o", directory / build.name
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [a for a in link_line(build) if not a.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def fate(stock, checked, samples, scratch, name, cmd):
    out = scratch / name
    refs = out / "tests/data/fate"
    refs.mkdir(parents=True)
    (out / "ffmpeg").symlink_to(checked / "ffmpeg")
    subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + name, samples, "", out,
                    shlex.join([str(x) for x in cmd])], cwd=out, check=True)
    if (refs / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
        raise ValueError(f"{name}: missing FATE result")


def corrected_editor(stock, work):
    editor = work / "ffmpeg-corrected-sei"
    if not editor.exists():
        # Build the original native CBS object with its retained VCL boundary
        # correction. Keep the stock FFmpeg executable and archives untouched.
        patched = native_fix(stock, work)
        link = link_line(stock)
        link.insert(1, patched)
        link[link.index("-o") + 1] = editor
        subprocess.run(link, cwd=stock, check=True)
    return editor


def orientation_rewrite(stock, checked, sample, work):
    opts = "h264_metadata=display_orientation=insert:rotate=90"
    plain = remux(stock / "ffmpeg", "h264", sample, None)[0]
    old, new = (remux(d / "ffmpeg", "h264", sample, opts)[0] for d in (stock, checked))
    if not new or old == plain:
        raise ValueError(f"{sample.name}: orientation was not inserted")
    if new == old:
        return new
    if "vive_seim_add" not in message_roots(checked):
        raise ValueError(f"{sample.name}: orientation rewrite differs from stock")
    reference = remux(corrected_editor(stock, work), "h264", sample, opts)[0]
    if new != reference:
        raise ValueError(f"{sample.name}: orientation rewrite differs from corrected native FFmpeg")

    def units(stream):
        return [n for n in re.split(rb"\x00{2,}\x01", stream) if n]

    before, after = units(old), units(reference)
    if sorted(before) != sorted(after) or [u for u in before if u[0] & 31 != 6] != [
        u for u in after if u[0] & 31 != 6
    ]:
        raise ValueError(f"{sample.name}: the native correction changed more than SEI placement")
    print(f"{sample.name}: corrected native and Surface place prefix SEI before the IDR; "
          f"the {len(after)} NAL payloads match the original")
    return new


def all_conformance(stock, checked, samples, work):
    upstream = stock / "src/tests/fate"
    cases = re.findall(r"^fate-(h264-conformance-[^:]+):\s+CMD\s*=\s*(framecrc [^\n]+)",
                       (upstream / "h264.mak").read_text(), re.M)

    def rewrite_and_decode(case):
        name, command = case
        args = shlex.split(command)
        source = next(arg for arg in args if arg.startswith("$(TARGET_SAMPLES)/h264-conformance/"))
        path = samples / source.removeprefix("$(TARGET_SAMPLES)/")
        filters = "h264_metadata=aud=insert:colour_primaries=9:matrix_coefficients=9"
        a, b = (remux(build / "ffmpeg", "h264", path, filters)[0] for build in (stock, checked))
        if not a or a != b:
            raise ValueError(f"{name}: rewritten bytes differ")
        with tempfile.TemporaryDirectory(dir=work) as temp:
            folder = Path(temp)
            raw = folder / "rewritten.264"
            raw.write_bytes(b)
            args[args.index(source)] = str(raw)
            fate(stock, checked, samples, folder, name, args)
        return len(b)

    with ThreadPoolExecutor() as workers:
        total = sum(workers.map(rewrite_and_decode, cases))
    print(f"{len(cases)} complete official conformance streams, {total:,} rewritten bytes and all frame references match")

    fixture = (upstream / "cbs.mak").read_text()
    references = 0
    for group, directory in (("CONFORMANCE_", "h264-conformance"), ("", "h264")):
        table = re.search(r"^FATE_CBS_H264_" + group + r"SAMPLES = (.+?)\n\n", fixture, re.M | re.S)
        for filename in table[1].replace("\\", " ").split():
            name = "cbs-h264-" + Path(filename).stem
            path = samples / directory / filename
            with tempfile.TemporaryDirectory(dir=work) as temp:
                fate(stock, checked, samples, Path(temp), name,
                     ["md5", "-c:v", "h264", "-i", path, "-c:v", "copy", "-y", "-bsf:v", "h264_metadata", "-f", "h264"])
            references += 1
    print(f"{references} official full-stream AVC CBS rewrite references match")


def run(stock, checked, samples, cc, conformance=False):
    tape, count = records()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        observations = []
        roots = {"vive_" + name for name in ROOTS}
        for build, selected in ((stock, False), (checked, True)):
            symbols = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h264.o"], text=True).split()
            if {s.lstrip("_") for s in symbols} & roots != (roots if selected else set()):
                raise ValueError(f"{build}: unexpected registered AVC SEI workers")
            observations.append(subprocess.check_output([client(build, work, cc)], input=tape))
        a, b = observations
        if a != b or not a:
            i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            record = re.findall(rb'record (\d+), type (\d+)', a[:i])[-1:]
            raise ValueError(f"SEI observation {record} differs at byte {i}: {a[i-48:i+60]!r}, {b[i-48:i+60]!r}")
        print(f"{count} payloads using all seven SEI descriptors; {len(a)} field, cursor, trace, diagnostic and buffer bytes match")
        for filename in ("sei-1.h264", "frame-packing-temporal.h264", "frame-packing-skip-cancel.h264"):
            sample = samples / "h264" / filename
            rewritten = orientation_rewrite(stock, checked, sample, work)
            path = work / filename
            path.write_bytes(rewritten)
            old, new = (remux(d / "ffmpeg", "h264", path, "trace_headers", trace=True) for d in (stock, checked))
            if old != new or not any(b"Display Orientation" in line for line in old[1]):
                raise ValueError(f"{filename}: inserted display-orientation trace differs")
            print(f"{filename}: {len(rewritten)} rewritten bytes and {len(old[1])} first-frame trace records match")
        sei = samples / "h264" / "sei-1.h264"
        fate(stock, checked, samples, work, "cbs-h264-sei-1",
             ["md5", "-c:v", "h264", "-i", sei, "-c:v", "copy", "-y", "-bsf:v", "h264_metadata", "-f", "h264"])
        name = "h264-conformance-aud_mw_e"
        sample = samples / "h264-conformance/AUD_MW_E.264"
        data = remux(checked / "ffmpeg", "h264", sample, "h264_metadata=display_orientation=insert:rotate=0:flip=horizontal")[0]
        output = work / "decoded.264"
        output.write_bytes(data)
        fate(stock, checked, samples, work, name, ["framecrc", "-noautorotate", "-i", output])
        print("upstream CBS SEI rewrite and decoded H.264 FATE references match")
        if conformance:
            all_conformance(stock, checked, samples, work)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    cli.add_argument("--all-conformance", action="store_true",
                     help="rewrite and decode every upstream AVC conformance stream and run its CBS references")
    args = cli.parse_args()
    run(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc, args.all_conformance)
