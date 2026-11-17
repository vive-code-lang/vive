"""Build the binary32 DSP used by FFmpeg's registered Layer III decoder."""
from pathlib import Path
from functools import cache
import errno
import os
import shlex
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


# The decoder imports these roots. Each .o retains a stable name for the
# differential client, which substitutes individual arithmetic controls.
REGISTERED = {
    "mp3_antialias_float": ("antialias", HERE / "antialias.vive"),
    "mp3_requant_float": ("requant", HERE / "requant.vive"),
    "mp3_requant_host": ("requant_host", HERE.parent / "requant.vive"),
    "mp3_stereo_float": ("stereo", HERE.parent / "stereo.vive"),
    "mp3_imdct_float": ("imdct", HERE / "imdct/granule.vive"),
    "mp3_dct32_float": ("dct32", HERE / "dct32/dct32.vive"),
    "mp3_float_window": ("window", HERE / "window.vive"),
}


@cache
def scalar_order(cc, flags, runner):
    """Observe contraction and signed zero using exactly the native compiler."""
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / "scalar-order"
        subprocess.run([cc, "-O3", "-fno-signed-zeros", *flags, HERE / "scalar_order.c",
                        "-o", exe], check=True)
        try:
            line = subprocess.check_output([*runner, exe], text=True)
        except OSError as error:
            if error.errno in (errno.ENOEXEC, getattr(errno, "EBADARCH", None)):
                return None
            # A foreign ELF interpreter can be absent even when the executable exists.
            if not runner and error.errno == errno.ENOENT and exe.is_file():
                return None
            raise
    return tuple(map(int, line.split()))


def native_order(cc):
    return scalar_order(cc, tuple(shlex.split(os.environ.get("CFLAGS", ""))),
                        tuple(shlex.split(os.environ.get("TARGET_EXEC", ""))))


def install_window_order(directory, cc):
    header = HERE / "mp3_window_order.h"
    order = native_order(cc)
    fused, negative = order or (0, 0)
    (directory / header.name).write_text(
        f"#define MP3_KNOWN_SCALAR_ORDER {int(order is not None)}\n"
        f"#define MP3_SCALAR_CONTRACTION {fused}\n"
        f"#define MP3_NEGATIVE_DOT {negative}\n" + header.read_text())


def objects(out, core, cc, *, native=None, runtime=None, butterfly=None, window=None, requant=None, sanitize=False):
    compiler = native or core / ".lake/build/bin/nativeC"
    runtime = runtime or core / "runtime"
    order = native_order(cc)
    pair = "mp3_aa_pair_fused" if order and order[0] else "mp3_aa_pair_split"
    sources = [("butterfly", butterfly or HERE / "butterfly.vive", pair, "vive_mp3_aa_pair")]
    overrides = {"window": window, "requant": requant}
    for name, (unit, source) in REGISTERED.items():
        sources.append((unit, overrides.get(unit) or source, name, "vive_" + name))
    flags = ["-std=c11", "-O3", "-fPIC", "-fno-fast-math", "-frounding-math", "-ffp-contract=off"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    out.mkdir(parents=True, exist_ok=True)
    compiled = []
    for unit, source, procedure, symbol in sources:
        emitted = out / (unit + ".c")
        obj = emitted.with_suffix(".o")
        with emitted.open("w") as stream:
            grant = ["--trust-foreign-module", source] if unit in ("antialias", "requant_host") else []
            subprocess.run([compiler, "export", source, procedure, symbol, *grant], stdout=stream, check=True)
        subprocess.run([cc, *flags, "-I", runtime, "-c", emitted, "-o", obj], check=True)
        compiled.append(obj)
    return compiled


def append(out, core, cc, *, native=None, runtime=None):
    shutil.copyfile(HERE / "adapter.h", out / "include/vive_mpaudio_float.h")
    install_window_order(out / "include", cc)
    shutil.copyfile(HERE / "dct32/dct32_adapter.h", out / "include/vive_mp3_dct32.h")
    compiled = objects(out / "float", core, cc, native=native, runtime=runtime)
    subprocess.run(["ar", "rcs", out / "libvive_mpaudio.a", *compiled], check=True)
