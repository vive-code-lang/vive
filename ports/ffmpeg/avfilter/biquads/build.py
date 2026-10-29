"""Build the checked pass and band filter routines for FFmpeg."""
from pathlib import Path
import shutil

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "channels.vive": ("biquad_channel", "biquad_plane_copy", "biquad_plane_zero", "biquad_plane_slide"),
    "direct.vive": ("biquad_di_f64",),
    "direct32.vive": ("biquad_di_f32",),
    "frames.vive": ("biquad_frame", "biquad_activate", "biquad_storage", "biquad_uninit"),
    "pass.vive": ("biquad_pass_coefficients", "biquad_band_coefficients", "biquad_allpass_coefficients",
                  "biquad_equalizer_coefficients", "biquad_equalizer_zdf", "biquad_pass_zdf"),
    "reverse.vive": ("biquad_reverse",),
    "shelf.vive": ("biquad_shelf_beta", "biquad_shelf_one", "biquad_shelf_two", "biquad_shelf_zdf", "biquad_tilt_gain"),
    "setup.vive": ("biquad_formats", "biquad_frequency", "biquad_command"),
    "stream.vive": ("biquad_section_f32", "biquad_section_f64"),
    "transform.vive": ("biquad_normalize", "biquad_transform", "biquad_taps_f32"),
    "user_taps.vive": ("biquad_user_taps",),
    "width.vive": ("biquad_width",),
}


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "biquads_frame_io.h", out / "biquads_frame_io.h")
    return annexb_build.library(
        HERE, out, runtime.parent, native, cc,
        ("-fno-fast-math", "-frounding-math", "-ffp-contract=off"),
        False, ROOTS, "biquads.h", "VIVE_BIQUADS_LOCAL",
    )
