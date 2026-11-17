"""Build the AV1 syntax for the codec and MOV muxer's CBS instances."""
from pathlib import Path

from cbs.instances import archive

HERE = Path(__file__).resolve().parent
FAMILIES = {
    "sequence": ("obu_header", "trailing_bits", "byte_alignment", "color_config", "timing_info",
                 "decoder_model_info", "sequence_header_obu", "temporal_delimiter_obu"),
    "tiles": ("set_frame_refs", "superres", "frame_size", "render_size", "frame_size_with_refs",
              "interpolation", "tile_info", "tile_group"),
    "controls": ("segmentation", "loop_filter", "skip_mode"),
    "coding": ("quantization_params", "delta_q_params", "delta_lf_params", "cdef_params", "lr_params",
               "read_tx_mode", "frame_reference_mode", "global_motion_param", "global_motion_params",
               "film_grain_params"),
    "frame": ("uncompressed", "frame_copy", "frame_header", "frame_obu"),
    "metadata": ("tile_list", "metadata_kind", "hdr_cll", "hdr_mdcv", "scalability",
                 "scalability_structure", "t35", "timecode", "byte_payload", "payload_extent"),
}
PROCEDURES = {family: tuple("cbs_av1_syntax_" + name for name in names)
              for family, names in FAMILIES.items()}
ROOTS = tuple(root for roots in PROCEDURES.values() for root in roots)
FORMAT_ROOTS = tuple(root for family, roots in PROCEDURES.items() if family != "metadata" for root in roots)


def library(out, compiler, cc, runtime):
    fields = HERE / "fields.vive"
    state = HERE / "syntax_state.vive"
    references = HERE.parent / "cbs" / "state.vive"
    extra = {"sequence": (state,), "coding": (state,), "tiles": (references,),
             "controls": (HERE / "tiles.vive", references)}
    groups = []
    for family, roots in PROCEDURES.items():
        source = HERE / (family + ".vive")
        groups.append((source, roots, (source, fields, *extra.get(family, ()))))
    header = "av1_syntax_api.h"
    adapters = sorted(path.name for path in HERE.glob("av1_syntax_*")
                      if path.suffix in (".h", ".inc") and path.name != header)
    return archive(out, compiler, runtime, cc, HERE, header, adapters,
                   "libvive_av1_syntax.a", groups, format_roots=FORMAT_ROOTS)


if __name__ == "__main__":
    import argparse
    import os

    core = HERE.parents[3] / "core"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="directory for the archive and adapter headers")
    parser.add_argument("--native-c", type=Path, default=core / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()
    print(library(args.out.resolve(), args.native_c.resolve(), args.cc, core / "runtime"))
