"""Build and register the checked FFmpeg frequency-domain audio denoiser."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "tables": ("afftdn_bin_map", "afftdn_spread", "afftdn_smoothing", "afftdn_window"),
    "setup": ("afftdn_config",),
    "frame": ("afftdn_release", "afftdn_activate", "afftdn_slice", "afftdn_command"),
    "output": ("afftdn_shift_input", "afftdn_output"),
    "profile": ("afftdn_profile_setup", "afftdn_profile_channel", "afftdn_profile_parameters",
                "afftdn_sample_reset", "afftdn_sample_window", "afftdn_sample_accumulate", "afftdn_sample_finish"),
    "spectrum": ("afftdn_estimate", "afftdn_track", "afftdn_mask", "afftdn_smooth", "afftdn_apply_gain", "afftdn_synthesis"),
}
PCM = "pcm_f32le,pcm_f64le"
OPTIONS = ("--enable-filter=afftdn,aformat,aresample,asendcmd,asetpts,asetnsamples,asplit,anullsink",
           "--enable-demuxer=" + PCM + ",wav", "--enable-muxer=" + PCM + ",framecrc,wav",
           "--enable-decoder=" + PCM + ",pcm_s16le", "--enable-encoder=" + PCM + ",pcm_s16le")


def build_library(out, core, native, cc, flags, local):
    include = out / "afftdn"
    include.mkdir(parents=True, exist_ok=True)
    for h in HERE.glob("*.h"):
        shutil.copyfile(h, include / h.name)
    fp = tuple(core / f"std/ambient_{precision}.vive" for precision in ("f32", "f64"))
    dot = HERE / "dot.vive"
    window = HERE.parent / "analysis_window.vive"
    imported = {"tables": (dot,), "spectrum": (dot,), "setup": (HERE/"tables.vive", dot),
                "output": (window,), "frame": (HERE/"output.vive", window)}
    groups = []
    for name, names in ROOTS.items():
        source = HERE / f"{name}.vive"
        grants = (source,) if name == "profile" else (source, *imported.get(name, ()), *fp)
        groups.append((source, names, grants))
    return archive_exports(out, native, core/"runtime", cc, "afftdn/afftdn.h", "libvive_afftdn.a",
                           groups, ("-O3", "-fno-fast-math", *flags),
                           root_flags={"afftdn_profile_setup": ("-fno-math-errno",)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
