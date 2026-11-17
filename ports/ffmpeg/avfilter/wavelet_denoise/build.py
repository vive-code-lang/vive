"""Build the checked subband transform, noise model and registered wavelet filter."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "banks": ("afwtdn_coefficients",),
    "setup": ("afwtdn_config", "afwtdn_release"),
    "convolution": ("afwtdn_down", "afwtdn_down_inplace", "afwtdn_up", "afwtdn_add"),
    "noise": ("afwtdn_measure", "afwtdn_shrink"),
    "frames": ("afwtdn_channel", "afwtdn_activate", "afwtdn_command"),
}
OPTIONS = ("--enable-filter=afwtdn,asendcmd,asetpts,asettb,asetnsamples,asplit,anullsink,aresample,aformat",
           "--enable-demuxer=pcm_f64le,wav", "--enable-decoder=pcm_f64le,pcm_s16le",
           "--enable-encoder=pcm_f64le,pcm_s16le", "--enable-muxer=pcm_f64le,framecrc,wav")

def build_library(out, core, native, cc, flags, local):
    headers = out / "wavelet_denoise"
    headers.mkdir(parents=True, exist_ok=True)
    for h in HERE.glob("*.h"):
        shutil.copyfile(h, headers / h.name)
    ambient = core / "std/ambient_f64.vive"
    modules = {"banks": (), "setup": (), "convolution": (), "noise": (ambient,),
               "frames": (HERE / "transform.vive", HERE / "noise.vive", ambient)}
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"), *modules[name]))
              for name, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "wavelet_denoise/wavelet.h",
                           "libvive_afwtdn.a", groups, ("-O3", "-fno-fast-math", *flags))

def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)

if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, feature="afwtdn", version3=False, programs=("ffmpeg",))
