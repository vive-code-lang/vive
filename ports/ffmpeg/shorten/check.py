"""Exercise both Shorten registrations and the shared raw packet reader against pinned FFmpeg."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from upstream.packages.shorten import packages
from upstream.packages.raw_demux import package as raw_demux
from upstream.registered_client import compile_recipe, link_client, overlay, registered_object
from shorten.decoder import check as decoder
from shorten.format import check as demux


def clients(stock, work, native):
    """Observe real allocator calls in only the owning FFmpeg translation units."""
    link = work / "link"
    decoder_pkg, format_pkg = packages
    groups = (
        (decoder_pkg, ("av_fast_realloc", "av_reallocp_array", "av_freep")),
        (format_pkg, ()),
        (raw_demux, ("avformat_new_stream", "av_new_packet", "avio_read_partial")),
    )
    objects = {"stock": [], "surface": []}
    archives = []
    for provider, hooks in groups:
        rel = Path(provider.caller + ".c")
        modified = overlay(stock, work, provider)
        cc = compile_recipe(stock, rel)[0]
        archives.append(provider.library(link, native, cc, CORE / "runtime"))
        for arm, source in (("stock", stock / "src" / rel), ("surface", modified)):
            flags = ["-D" + symbol + "=shorten_test_" + symbol for symbol in hooks]
            if arm == "surface":
                flags += ["-I" + str(link), "-DCONFIG_LIBVIVE_" + provider.feature.upper().replace("-", "_") + "=1"]
            obj = work / (arm + "-" + rel.with_suffix(".o").name)
            objects[arm].append(registered_object(stock, rel, source, obj, *flags))
    # The stream owner frees its codec parameters in avformat.c. Its allocator
    # and the raw packet reader may run in different translation units.
    rel = Path("libavformat/avformat.c")
    owner = registered_object(stock, rel, stock / "src" / rel, work / "owner.o",
                              "-Davcodec_parameters_free=shorten_test_avcodec_parameters_free")
    programs = {name: [] for name in ("decoder", "format")}
    for arm, (codec, format_obj, raw) in objects.items():
        for role, objs, libs in (("decoder", [codec], archives[:1]), ("format", [format_obj, raw, owner], archives[1:])):
            exe = work / (role + "-" + arm)
            link_client(stock, HERE / role / "api.c", exe, objs, libs if arm == "surface" else [])
            programs[role].append(exe)
    return programs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured FFmpeg 8.1.1 with ffprobe and object dependencies")
    parser.add_argument("original", type=Path, help="lossless-audio/luckynight-partial.shn from FATE")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--ldc", type=Path, help="directory of LDC 123_*shn.sph originals, if available")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        programs = clients(args.stock.resolve(), Path(temp), args.native.resolve())
        result = {
            "decoder": decoder.check(programs["decoder"], args.original, args.ldc),
            "demuxer": demux.check(programs["format"], args.original),
        }
        if args.report:
            args.report.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result))
