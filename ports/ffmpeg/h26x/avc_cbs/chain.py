"""Qualify the complete registered AVC coded-bitstream path, including length-prefixed MP4."""
import argparse
from collections import defaultdict
from importlib import import_module
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h264_nal_build import NAMES as PAYLOAD
from h26x.avc_cbs_sei.check import all_conformance
from h26x.tests.decoded_planes import compare_planes

# Each package names the actual FFmpeg object that calls its checked procedures.
# Several packages contribute to the same CBS registration.
PACKAGES = (
    "avc_cbs", "avc_cbs_parameters", "avc_cbs_sei", "avc_cbs_slice", "avc_cbs_syntax",
    "h26x_configuration", "h26x_cbs", "cbs_io", "cbs_primitives", "cbs_content", "cbs_fragment",
    "cbs_sei_messages", "cbs_sei_syntax", "nal_headers", "nal_packet",
    "bsf_h26x_metadata", "bsf_cbs_units",
)


def registrations(stock, checked):
    workers = defaultdict(set)
    workers["libavcodec/h2645_parse"].update(PAYLOAD)
    for module in PACKAGES:
        package = import_module("upstream.packages." + module).package
        workers[package.caller].update(package.roots)
        if module == "bsf_cbs_units":
            for caller, roots in package.additional_callers:
                workers[caller].update(roots)
    for caller, names in sorted(workers.items()):
        expected = {"vive_" + name for name in names}
        for build, selected in ((stock, set()), (checked, expected)):
            output = subprocess.check_output(["nm", "-u", build / (caller + ".o")], text=True)
            seen = {line.split()[-1].lstrip("_") for line in output.splitlines() if line.split()}
            if (seen & expected) != selected:
                raise ValueError(f"{build}/{caller}: expected {selected}, found {seen & expected}")
        print(f"{caller}: {len(expected)} checked workers")
    print(f"{len(PACKAGES) + 1} providers, {sum(map(len, workers.values()))} worker imports")


def mp4(program, source, filters):
    args = [program, "-v", "error", "-nostdin", "-i", source, "-map", "0:v:0", "-c:v", "copy",
            "-map_metadata", "-1", "-fflags", "+bitexact", "-flags:v", "+bitexact"]
    if filters:
        args += ["-bsf:v", filters]
    args += ["-movflags", "empty_moov+frag_keyframe+default_base_moof", "-f", "mp4", "pipe:1"]
    return subprocess.check_output(args)


def run(stock, checked, samples, full):
    registrations(stock, checked)
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        for filename in ("late-sei.mp4", "twofields_packet.mp4"):
            source = samples / "h264" / filename
            opts = "h264_metadata=aud=insert:colour_primaries=9:matrix_coefficients=9"
            plain = mp4(stock / "ffmpeg", source, None)
            a, b = (mp4(build / "ffmpeg", source, opts) for build in (stock, checked))
            if b"avcC" not in a or a == plain or a != b:
                raise ValueError(f"{filename}: AVC configuration or sample payload differs")
            input_path, output_path = work / "input.mp4", work / "rewritten.mp4"
            input_path.write_bytes(plain)
            output_path.write_bytes(b)
            total = compare_planes(stock / "ffmpeg", input_path, checked / "ffmpeg", output_path)
            print(f"{filename}: {len(a):,} rewritten container bytes and {total:,} decoded plane bytes match")
        if full:
            all_conformance(stock, checked, samples, work)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "samples"):
        p.add_argument(arg, type=Path)
    p.add_argument("--all-conformance", action="store_true")
    a = p.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.all_conformance)
