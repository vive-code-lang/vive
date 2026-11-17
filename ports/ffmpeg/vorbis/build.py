"""Build the registered Vorbis encoder and decoder in FFmpeg 8.1.1."""
from pathlib import Path
import argparse
import os
import subprocess

from avutil.local_exports import archive_exports
from vorbis.dec_floor import build as dec_floor
from vorbis.dec_packet import build as dec_packet
from vorbis.dec_residue import build as dec_residue
from vorbis.dec_setup import build as dec_setup
from vorbis.enc_packet import build as enc_packet
from vorbis.enc_setup import build as enc_setup

HERE = Path(__file__).resolve().parent
COMPONENTS = (dec_setup, dec_floor, dec_residue, dec_packet, enc_setup, enc_packet)
PARSER = ("vp_ident", "vp_modes", "vp_duration")
COMMON = ("vorbis_nth_root", "vorbis_codewords", "vorbis_floor_neighbors", "vorbis_floor_render")
SPECTRUM = ("vorbis_couple", "vorbis_floor_fit", "vorbis_normalize", "vorbis_nearest",
            "vorbis_residue_classes", "vorbis_collect", "vorbis_subtract")
ENCODE = ("vorbis_floor_bits", "vorbis_residue_bits")


def install_header(source, dest):
    data = source.read_bytes()
    if not dest.exists() or data != dest.read_bytes():
        dest.write_bytes(data)


def library(out, native, cc, runtime, *, jobs=1):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("common", "dsp", "encode", "parser"):
        install_header(HERE / f"{name}_host.h", out / f"vorbis_{name}_host.h")
    install_header(HERE / "vorbis_checked.h", out / "vorbis_checked.h")
    groups = [(HERE / "parser.vive", PARSER, ()),
              (HERE / "common.vive", (*COMMON, "vorbis_floor_pack"), ()),
              (HERE / "spectrum.vive", (*SPECTRUM, "vorbis_accumulate"), (HERE / "math.vive",)),
              (HERE / "encode.vive", ENCODE, (HERE / "encode.vive",))]
    abi = ['#include "vorbis_checked.h"']
    for component in COMPONENTS:
        groups.extend(component.GROUPS)
        for header in component.HEADERS:
            install_header(header, out / header.name)
            if header.name.endswith("_abi.h"):
                abi.append(f'#include "{header.name}"')
    (out / "vorbis_exports.h").write_text("\n".join(abi) + "\n")
    return archive_exports(out, native, runtime, cc, "vorbis_exports.h", "libvive_vorbis.a", groups, jobs=jobs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="archive/header directory used at configure")
    parser.add_argument("--core", type=Path, default=HERE.parents[2] / "core")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("-j", "--jobs", type=int, default=os.cpu_count(), help="parallel Surface modules")
    parser.add_argument("--smoke", type=Path, metavar="BUILD", help="relink a configured build and run three Vorbis tests")
    parser.add_argument("--samples", type=Path, default=os.environ.get("SAMPLES"))
    args = parser.parse_args()
    if args.smoke and not args.samples:
        parser.error("--smoke needs --samples or SAMPLES")
    core = args.core.resolve()
    library(args.out.resolve(), core / ".lake/build/bin/nativeC", args.cc, core / "runtime", jobs=args.jobs)
    if args.smoke:
        # FFmpeg records the external library by -l name. Force the program
        # links while letting make rebuild any changed adapter objects.
        subprocess.run(["make", f"-j{args.jobs}", "-W", "fftools/ffmpeg.o", "-W", "fftools/ffprobe.o",
                        f"SAMPLES={args.samples.resolve()}", "ffmpeg", "ffprobe", "fate-vorbis-1",
                        "fate-vorbis-encode-1", "fate-ogg-vorbis-copy-chained-meta"], cwd=args.smoke, check=True)
        from vorbis.check import codec_imports
        codec_imports(args.smoke, selected=True)
