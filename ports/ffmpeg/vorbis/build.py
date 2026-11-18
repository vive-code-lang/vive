"""Build the registered Vorbis encoder and decoder in FFmpeg 8.1.1."""
from pathlib import Path
import argparse
import os
from dataclasses import replace
from functools import partial

from avutil.local_exports import archive_exports
from native_exports import publish_header, publish_if_changed

HERE = Path(__file__).resolve().parent
READER = HERE / "dec_setup/reader.vive"
TABLES = HERE / "enc_setup/tables.vive"


def host(module, *roots, imports=()):
    source = HERE / (module + ".vive")
    return source, roots, (source, *imports)


PARSER = ("vp_ident", "vp_modes", "vp_duration")
COMMON = ("vorbis_nth_root", "vorbis_codewords", "vorbis_floor_neighbors", "vorbis_floor_render")
SPECTRUM = ("vorbis_couple", "vorbis_floor_fit", "vorbis_normalize", "vorbis_nearest",
            "vorbis_residue_classes", "vorbis_collect", "vorbis_subtract")
DECODER = (
    host("dec_setup/books", "vds_books", "vds_expand_vectors", imports=(READER,)),
    host("dec_setup/floors", "vds_floors", "vds_floor_one", "vds_floor_zero", "vds_floor_posts",
         "vds_floor_map", imports=(READER,)),
    host("dec_setup/configuration", "vds_time_domains", "vds_residues", "vds_mappings", "vds_modes", imports=(READER,)),
    host("dec_setup/lifecycle", "vds_ident", "vds_setup", "vds_free", "vds_open", "vds_flush", imports=(READER,)),
    host("dec_floor/floors", "vdf_floor0", "vdf_floor1"),
    host("dec_residue/decode", "vdr_decode"),
    host("dec_packet/audio", "vdp_audio"),
    host("dec_packet/frame", "vdp_frame"),
)
ENCODER = (
    host("encode", "vorbis_floor_bits", "vorbis_residue_bits"),
    (HERE / "enc_setup/headers.vive", ("ves_headers",), ()),
    host("enc_setup/tables", "ves_lengths", "ves_vectors", "ves_floor_rows", "ves_floor_books",
         "ves_residue_books", "ves_limits"),
    host("enc_setup/lifecycle", "ves_open", "ves_close", imports=(TABLES,)),
    host("enc_packet/audio", "vep_move"),
    host("enc_packet/packet", "vep_packet"),
)
GROUPS = (
    (HERE / "parser.vive", PARSER, ()),
    (HERE / "common.vive", (*COMMON, "vorbis_floor_pack"), ()),
    (HERE / "spectrum.vive", (*SPECTRUM, "vorbis_accumulate"), (HERE / "math.vive",)),
    *DECODER,
    *ENCODER,
)


def entries(groups):
    return tuple(root for _, names, _ in groups for root in names)


CALLERS = (
    ("libavcodec/vorbis_parser", PARSER),
    ("libavcodec/vorbis", COMMON),
    ("libavcodec/vorbisdsp", ("vorbis_couple",)),
    ("libavcodec/vorbisdec", (*entries(DECODER), "vorbis_accumulate")),
    ("libavcodec/vorbisenc", (*entries(ENCODER), *SPECTRUM, "vorbis_floor_pack")),
)


def library(out, native, cc, runtime, *, jobs=1):
    out.mkdir(parents=True, exist_ok=True)
    archive = archive_exports(out, native, runtime, cc, None, "libvive_vorbis.a", GROUPS,
                             incremental=True, jobs=jobs)
    for caller, roots in CALLERS:
        publish_header(out, Path(caller).name + "_checked.h", roots)
    for directory in {source.parent for source, _, _ in GROUPS}:
        for header in directory.glob("*.h"):
            name = "vorbis_" + header.name if header.name.endswith("_host.h") else header.name
            publish_if_changed(out / name, header.read_bytes())
    return archive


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
    native = core / ".lake/build/bin/nativeC"
    runtime = core / "runtime"
    if args.smoke:
        from upstream.consumer import Installation, locked, rebuild
        from upstream.packages.vorbis import package
        package = replace(package, library=partial(library, jobs=args.jobs))
        targets = [f"SAMPLES={args.samples.resolve()}", "fate-vorbis-1", "fate-vorbis-encode-1",
                   "fate-ogg-vorbis-copy-chained-meta"]
        with locked(args.smoke / "consumer"):
            installation = Installation.configured(args.smoke, package.feature, args.out)
            rebuild(installation, package, native, runtime, args.cc, args.jobs, targets)
    else:
        library(args.out.resolve(), native, args.cc, runtime, jobs=args.jobs)
