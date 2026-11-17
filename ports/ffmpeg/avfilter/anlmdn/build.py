"""Build the checked registered non-local means audio filter and its CPU-selected kernels."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "distance": ("anlmdn_distance", "anlmdn_distance_windows", "anlmdn_cache"),
    "channel": ("anlmdn_weights", "anlmdn_output", "anlmdn_slide"),
    "frames": ("anlmdn_config", "anlmdn_activate", "anlmdn_release"),
}
OPTIONS = ("--enable-filter=anlmdn,asendcmd,asetpts,asettb,asetnsamples,asplit,anullsink,aresample,aformat",
           "--enable-demuxer=pcm_f32le,wav", "--enable-decoder=pcm_f32le,pcm_s16le",
           "--enable-encoder=pcm_f32le,pcm_s16le", "--enable-muxer=pcm_f32le,framecrc,wav")

def build_library(out, core, native, cc, flags, local):
    headers = out / "anlmdn"
    headers.mkdir(parents=True, exist_ok=True)
    for h in HERE.glob("*.h"):
        shutil.copyfile(h, headers / h.name)
    ambient = core / "std/ambient_f32.vive"
    modules = {"distance": (), "channel": (HERE / "distance.vive", ambient), "frames": ()}
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"), *modules[name]))
              for name, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "anlmdn/anlmdn.h",
                           "libvive_anlmdn.a", groups, ("-O3", "-fno-fast-math", *flags))

def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)

if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, feature="anlmdn", version3=False, programs=("ffmpeg",))
