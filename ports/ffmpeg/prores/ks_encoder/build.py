"""Build the registered FFmpeg Kostya ProRes software encoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(HERE.parents[1]))

from avutil.local_exports import archive_exports
from prores.ks_encoder.config_build import CONFIG_ROOTS, prepare_config_headers

MODULES = {
    "coefficients.vive": ("prores_ks_coefficients",),
    "alpha.vive": ("prores_ks_alpha_plane", "prores_ks_alpha_rows"),
    "packet.vive": ("prores_ks_frame_header", "prores_ks_picture_header", "prores_ks_slice_prefix",
                    "prores_ks_slice_fields", "prores_ks_span_size", "prores_ks_scale_matrix",
                    "prores_ks_plane_geometry"),
    "frame.vive": ("prores_ks_encode_frame",),
    "workers.vive": ("prores_ks_seed_nodes", "prores_ks_init_workers", "prores_ks_close_workers"),
    "rate.vive": ("prores_ks_rate_row",),
    "transform.vive": ("prores_ks_blocks",),
    "config.vive": CONFIG_ROOTS,
}
COMMON_ROOTS = ("prores_ks_frame_header", "prores_ks_picture_header", *CONFIG_ROOTS)
ROOTS = tuple(root for roots in MODULES.values() for root in roots if root not in COMMON_ROOTS)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    prepare_config_headers(out, compiler)
    for name in ("prores_ks_vive.h", "prores_ks_adapter.h", "prores_ks_planes.h",
                 "prores_ks_frame.h", "prores_ks_workers.h", "rate.h", "rate_api.h", "transform.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, "prores_ks_vive.h", "libvive_prores_ks.a",
                           [(HERE / name, roots, (HERE / name,) if name in ("frame.vive", "workers.vive", "rate.vive") else ())
                            for name, roots in MODULES.items()])


if __name__ == "__main__":
    import argparse
    import os

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--native", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()
    core = args.core.resolve()
    print(library(args.output.resolve(), args.native or core / ".lake/build/bin/nativeC", args.cc, core / "runtime"))
