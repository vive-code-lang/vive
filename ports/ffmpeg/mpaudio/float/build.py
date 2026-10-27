"""Add the checked x86-64 binary32 DSP to an existing Layer III archive."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent


def objects(out, core, cc, *, native=None, runtime=None, butterfly=None, window=None, requant=None, sanitize=False):
    compiler = native or core / ".lake/build/bin/nativeC"
    runtime = runtime or core / "runtime"
    arithmetic = [("butterfly", butterfly or HERE / "butterfly.vive", "mp3_aa_pair_split", "vive_mp3_aa_pair"),
                  ("window", window or HERE / "window.vive", "mp3_float_window", "vive_mp3_float_window"),
                  ("requant", requant or HERE / "requant.vive", "mp3_requant_float", "vive_mp3_requant_float")]
    layout = HERE / "antialias.vive"
    sources = [("antialias", layout, "mp3_antialias_float", "vive_mp3_antialias_float"), *arithmetic]
    flags = ["-std=c11", "-O3", "-fPIC", "-fno-fast-math", "-frounding-math", "-ffp-contract=off"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    out.mkdir(parents=True, exist_ok=True)
    compiled = []
    for unit, source, procedure, symbol in sources:
        emitted = out / (unit + ".c")
        obj = emitted.with_suffix(".o")
        with emitted.open("w") as stream:
            grant = ["--trust-foreign-module", layout] if source == layout else []
            subprocess.run([compiler, "export", source, procedure, symbol, *grant], stdout=stream, check=True)
        subprocess.run([cc, *flags, "-I", runtime, "-c", emitted, "-o", obj], check=True)
        compiled.append(obj)
    return compiled


def append(out, core, cc, *, native=None, runtime=None):
    shutil.copyfile(HERE / "adapter.h", out / "include/vive_mpaudio_float.h")
    compiled = objects(out / "float", core, cc, native=native, runtime=runtime)
    subprocess.run(["ar", "rcs", out / "libvive_mpaudio.a", *compiled], check=True)
