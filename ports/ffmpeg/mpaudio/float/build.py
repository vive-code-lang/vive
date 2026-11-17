"""Build the binary32 DSP used by FFmpeg's registered Layer III decoder."""
from pathlib import Path
from functools import cache
import errno
import os
import shlex
import shutil
import subprocess
import tempfile

from ports.ffmpeg.mpaudio.float.fenv.stereo_order import install_stereo_order
from ports.ffmpeg.mpaudio.float.fenv.window_profile import window_profile

HERE = Path(__file__).resolve().parent


# The decoder imports these roots. Each .o retains a stable name for the
# differential client, which substitutes individual arithmetic controls.
REGISTERED = {
    "mp3_antialias_float": ("antialias", HERE / "antialias.vive"),
    "mp3_requant_float": ("requant", HERE / "requant.vive"),
    "mp3_requant_host": ("requant_host", HERE.parent / "requant.vive"),
    "mp3_stereo_registered": ("stereo", HERE.parent / "stereo.vive"),
    "mp3_imdct_float": ("imdct", HERE / "imdct/granule.vive"),
    "mp3_dct32_float": ("dct32", HERE / "dct32/dct32.vive"),
    "mp3_float_window": ("window", HERE / "window.vive"),
    "mp3_antialias_host": ("antialias_host", HERE / "antialias.vive"),
    "mp3_stereo_host": ("stereo_host", HERE.parent / "stereo.vive"),
    "mp3_imdct_host": ("imdct_host", HERE / "imdct/granule.vive"),
    "mp3_dct32_host": ("dct32_host", HERE / "dct32/dct32.vive"),
    "mp3_float_window_host": ("window_host", HERE / "window.vive"),
}


@cache
def _observed_order(cc, flags, runner):
    """Observe the caller's contraction, window prefix and antialias operation order."""
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / "scalar-order"
        subprocess.run([cc, "-O3", "-fno-math-errno", "-fno-signed-zeros", *flags, HERE / "scalar_order.c",
                        "-o", exe], check=True)
        try:
            line = subprocess.check_output([*runner, exe, "--all"], text=True)
        except OSError as error:
            if error.errno in (errno.ENOEXEC, getattr(errno, "EBADARCH", None)):
                return None
            # A foreign ELF interpreter can be absent even when the executable exists.
            if not runner and error.errno == errno.ENOENT and exe.is_file():
                return None
            raise
    return tuple(map(int, line.split()))


def scalar_order(cc, flags, runner):
    observed = _observed_order(cc, flags, runner)
    return observed[:2] if observed else None


def native_order(cc, *, full=False):
    observed = _observed_order(cc, tuple(shlex.split(os.environ.get("CFLAGS", ""))),
                               tuple(shlex.split(os.environ.get("TARGET_EXEC", ""))))
    return observed if full or not observed else observed[:2]


def install_window_order(directory, cc, ffmpeg_source=None):
    header = HERE / "mp3_window_order.h"
    order = native_order(cc, full=True)
    fused, negative, prefix, aa = order or (0, 0, 0, -1)
    grouped = window_profile(cc, ffmpeg_source) if order is not None and not fused else 0
    (directory / header.name).write_text(
        f"#define MP3_KNOWN_SCALAR_ORDER {int(order is not None)}\n"
        f"#define MP3_GROUPED_WINDOW {grouped}\n"
        f"#define MP3_KNOWN_AA_ORDER {int(fused or aa >= 0)}\n"
        f"#define MP3_SCALAR_CONTRACTION {fused}\n"
        f"#define MP3_NEGATIVE_DOT {negative}\n"
        f"#define MP3_SPLIT_NEGATIVE_PREFIX {prefix}\n" + header.read_text())


def objects(out, core, cc, *, native=None, runtime=None, butterfly=None, window=None, requant=None, sanitize=False):
    compiler = native or core / ".lake/build/bin/nativeC"
    runtime = runtime or core / "runtime"
    fused, _, _, aa = native_order(cc, full=True) or (0, 0, 0, -1)
    pair = "fused" if fused else "add_split" if aa == 1 else "split"
    sources = [
        ("butterfly", butterfly or HERE / "butterfly.vive", "mp3_aa_pair_" + pair, "vive_mp3_aa_pair"),
        ("stereo_standalone", HERE.parent / "stereo.vive", "mp3_stereo_float", "vive_mp3_stereo_float"),
    ]
    ambient = {
        "antialias_host": "mp3_antialias_" + pair,
        "stereo_host": "mp3_stereo_registered",
        "imdct_host": "mp3_imdct_host",
        "dct32_host": "mp3_dct32_float",
        "window_host": "mp3_float_window",
    }
    overrides = {"window": window, "window_host": window, "requant": requant}
    for name, (unit, source) in REGISTERED.items():
        sources.append((unit, overrides.get(unit) or source, ambient.get(unit, name), "vive_" + name))
    flags = ["-include", HERE.parent / "adapter_vive.h",
             "-std=c11", "-O3", "-fPIC", "-fno-fast-math", "-frounding-math", "-ffp-contract=off"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    out.mkdir(parents=True, exist_ok=True)
    compiled = []
    for unit, source, procedure, symbol in sources:
        emitted = out / (unit + ".c")
        obj = emitted.with_suffix(".o")
        with emitted.open("w") as stream:
            grants = []
            if unit in ("antialias", "stereo", "stereo_host", "requant_host"):
                grants += ["--trust-foreign-module", source]
            if unit in ambient:
                numeric = HERE / "host_arithmetic.vive"
                grants += ["--use-module", HERE / "arithmetic.vive", numeric,
                           "--trust-foreign-module", numeric,
                           "--trust-foreign-module", HERE.parents[3] / "core/std/ambient_f32.vive"]
            subprocess.run([compiler, "export", source, procedure, symbol, *grants], stdout=stream, check=True)
        subprocess.run([cc, *flags, "-I", runtime, "-c", emitted, "-o", obj], check=True)
        compiled.append(obj)
    return compiled


def append(out, core, cc, *, native=None, runtime=None, ffmpeg_source=None):
    shutil.copyfile(HERE / "adapter.h", out / "include/vive_mpaudio_float.h")
    install_window_order(out / "include", cc, ffmpeg_source)
    install_stereo_order(out / "include", cc, ffmpeg_source)
    shutil.copyfile(HERE / "dct32/dct32_adapter.h", out / "include/vive_mp3_dct32.h")
    compiled = objects(out / "float", core, cc, native=native, runtime=runtime)
    subprocess.run(["ar", "rcs", out / "libvive_mpaudio.a", *compiled], check=True)
