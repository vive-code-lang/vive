"""Build the standalone MOV reader from checked Core and the C library."""
import argparse
import os
from pathlib import Path
import platform
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"
NAMES = ("mov_box", "mov_media_header", "mov_track_id", "mov_full_table", "mov_sizes",
         "mov_sample_size", "mov_stsc", "mov_runs", "mov_offset", "mov_edit", "mov_video_desc",
         "mov_avcc", "mov_descriptor", "mov_aac_config", "mov_tfhd", "mov_tfdt", "mov_trun",
         "mov_fragment_sample", "mov_data_offset", "mov_fragment_step", "mov_adts")


def build(out, native, runtime, sanitize=False, mutant=False):
    out.mkdir(parents=True, exist_ok=True)
    flags = ["-std=c11", "-O2", "-ffunction-sections", "-fdata-sections", "-I", runtime]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    source = HERE / "fragment.vive"
    if mutant:
        text = source.read_text()
        decision = "add pts dts cts"
        if text.count(decision) != 1:
            raise ValueError("cannot identify the fragment presentation clock")
        source = out / "mutant.vive"
        source.write_text(text.replace(decision, "set pts dts"))
        tables = out / "tables.vive"
        if not tables.exists():
            tables.symlink_to(HERE / "tables.vive")
    names = (*NAMES, "av_rescale_rnd")
    pairs = [arg for name in names for arg in (name, "vive_" + name)]
    subprocess.run([native, "export-many", source, out, *pairs], check=True)
    inputs = [out / ("vive_" + name + ".c") for name in names]
    exe = out / "vive-mov"
    cc = os.environ.get("CC", "cc")
    shared = out / "media_io.o"
    subprocess.run([cc, *flags, "-Dmain=unused_media_main", "-c", HERE.parent / "main.c", "-o", shared], check=True)
    gc = "-Wl,-dead_strip" if platform.system() == "Darwin" else "-Wl,--gc-sections"
    subprocess.run([cc, *flags, gc, HERE / "movie.c", HERE / "fragments.c", HERE / "command.c",
                    HERE / "reader.c", HERE / "probe.c", shared, *inputs, "-o", exe], check=True)
    return exe


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--mutate-cts", action="store_true", help="drop composition offsets in the checked fragment clock")
    a = p.parse_args()
    print(build(a.out.resolve(), a.native_c.resolve(), a.runtime.resolve(), a.sanitize, a.mutate_cts))
