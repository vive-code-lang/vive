"""Exercise registered VVC syntax, decode, and vvcC/Annex B conversions in one FFmpeg."""
import argparse
from collections import defaultdict
from pathlib import Path
import subprocess
import sys
import tempfile

PORT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h264_nal_build import NAMES as PAYLOAD
from h26x.tests.decoded_planes import compare_planes
from h26x.tests.vvc_conformance import decoded_references, rewrite
from upstream.packages import discover_packages

FEATURES = {
    "nal-headers", "nal-packet", "h26x-cbs", "h26x-configuration", "cbs-primitives", "cbs-content",
    "cbs-fragment", "cbs-io", "cbs-sei-messages", "cbs-sei-syntax", "vvc-parser", "vvc-cbs",
    "vvc-cbs-syntax", "vvc-cbs-timing", "vvc-cbs-vps", "vvc-cbs-sps", "vvc-cbs-pps",
    "vvc-cbs-adaptation", "vvc-cbs-references", "vvc-cbs-picture", "vvc-cbs-slice",
    "h26x-metadata", "cbs-units", "vvc-annexb",
}
VVC_CALLERS = {
    "libavcodec/cbs", "libavformat/cbs", "libavcodec/h2645_parse", "libavcodec/cbs_h2645",
    "libavcodec/cbs_h266", "libavcodec/cbs_sei", "libavcodec/vvc_parser",
    "libavcodec/bsf/h266_metadata", "libavcodec/bsf/trace_headers", "libavcodec/bsf/filter_units",
    "libavcodec/bsf/vvc_mp4toannexb",
}


def registrations(native, checked):
    packages = {p.feature: p for p in discover_packages() if p.feature in FEATURES}
    workers = defaultdict(set)
    workers["libavcodec/h2645_parse"].update(PAYLOAD)
    for feature in sorted(FEATURES):
        p = packages[feature]
        for caller, roots in ((p.caller, p.roots), *p.additional_callers):
            if caller in VVC_CALLERS:
                workers[caller].update(roots)
    total = 0
    for caller, roots in sorted(workers.items()):
        required = {"vive_" + root for root in roots}
        for build, expected in ((native, set()), (checked, required)):
            names = subprocess.check_output(["nm", "-u", build / (caller + ".o")], text=True).split()
            found = required & {n.lstrip("_") for n in names}
            if found != expected:
                raise ValueError(f"{build}/{caller}: unexpected worker imports {found ^ expected}")
        total += len(required)
        print(f"{caller}: {len(required)} registered workers")
    print(f"{len(packages) + 1} providers, {total} worker imports")


def roundtrip(native, checked, source, work, tag):
    flags = ["-nostdin", "-v", "error", "-xerror"]
    movie = []
    for build in (native, checked):
        target = work / f"{build.name}-{tag}.mp4"
        subprocess.run([build / "ffmpeg", *flags, "-fflags", "+genpts", "-i", source, "-map", "0:v:0",
                        "-c:v", "copy", "-tag:v", tag, "-map_metadata", "-1", "-fflags", "+bitexact",
                        "-flags:v", "+bitexact", target], check=True)
        movie.append(target)
    data = movie[0].read_bytes()
    if b"vvcC" not in data or tag.encode() not in data or data != movie[1].read_bytes():
        raise ValueError(f"{tag}: MP4 configurations or sample bytes differ")
    packets = []
    for build, source_movie in zip((native, checked), movie):
        packets.append(subprocess.check_output([build / "ffmpeg", *flags, "-i", source_movie, "-map", "0:v:0",
                       "-c:v", "copy", "-bsf:v", "vvc_mp4toannexb,vvc_metadata=aud=insert", "-f", "vvc", "-"]))
    if not packets[0] or packets[0] != packets[1]:
        raise ValueError(f"{tag}: length-prefixed sample conversion differs")
    result = work / (tag + ".vvc")
    result.write_bytes(packets[1])
    planes = compare_planes(native / "ffmpeg", source, checked / "ffmpeg", result)
    print(f"{tag}: {len(data):,} MP4 bytes, {len(packets[1]):,} rewritten Annex B bytes and {planes:,} decoded plane bytes match")


def run(native, checked, samples):
    registrations(native, checked)
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        rewrite(native, checked, samples, work / "edited")
        for corpus in (samples, work / "edited"):
            decoded_references(checked, corpus, work / corpus.name)
        for tag in ("vvc1", "vvi1"):
            roundtrip(native, checked, samples / "vvc/Hierarchical.bit", work, tag)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for n in ("native", "checked", "samples"):
        cli.add_argument(n, type=Path)
    a = cli.parse_args()
    run(a.native.resolve(), a.checked.resolve(), a.samples.resolve())
