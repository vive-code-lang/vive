"""Build the checked AIFF reader/writer and its file/pipe CLI."""
import argparse
import os
from pathlib import Path
import platform
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"
EXPORTS = ("aiff_form", "aiff_chunk", "aiff_comm", "aiff_channel", "aiff_version", "aiff_sound",
           "aiff_pcm", "aiff_extent", "aiff_packet", "aiff_metadata", "aiff_header")


def install_metadata(out, native, _cc, runtime):
    from native_exports import export_sources

    headers = out / "include"
    provider = headers / "vive_aiff_metadata"
    provider.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "aiff_metadata.h", headers / "aiff_metadata.h")
    for name in ("vive_core.h", "allocation.h"):
        shutil.copyfile(runtime / name, provider / name)
    writer = HERE / "write_metadata.vive"
    source, = export_sources(native, provider, [(writer, ("aiff_write_metadata",))],
                             grants=("--trust-foreign-module", writer))
    return source.replace(provider / "write.h")


def build(out, native, sanitize=False, runtime=None):
    out.mkdir(parents=True, exist_ok=True)
    generated = []
    for proc in EXPORTS:
        source = out / (proc + ".c")
        with source.open("wb") as f:
            subprocess.run([native, "export", HERE / "mux.vive", proc, "vive_" + proc], cwd=CORE, stdout=f, check=True)
        generated.append(source)
    flags = ["-O2", "-std=c11", "-ffunction-sections", "-fdata-sections", "-I", runtime or CORE / "runtime"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    cc = os.environ.get("CC", "cc")
    # The full CLI already provides its descriptor-safe open_output. Reuse it
    # here; the standalone linker discards the unrelated root entry point.
    shared = out / "media_io.o"
    subprocess.run([cc, *flags, "-Dmain=unused_media_main", "-c", HERE.parent / "main.c", "-o", shared], check=True)
    strip = "-Wl,-dead_strip" if platform.system()=="Darwin" else "-Wl,--gc-sections"
    exe = out / "vive-aiff"
    subprocess.run([cc, *flags, strip, HERE / "probe.c", HERE / "command.c", HERE / "stream.c", shared,
                    *generated, "-o", exe], check=True)
    return exe


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    print(build(a.out.resolve(), a.native_c.resolve(), a.sanitize, a.runtime.resolve()))
