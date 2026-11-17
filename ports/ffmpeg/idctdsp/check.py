"""Compare the selected codec callback table with the original FFmpeg build."""
import argparse
import os
import shutil
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def compare(stock, link, work):
    work.mkdir(parents=True, exist_ok=True)
    # Keep the actual patched translation unit and its stock control in one process.
    unit = work / "libavcodec/idctdsp.c"
    unit.parent.mkdir(exist_ok=True)
    shutil.copyfile(stock / "src/libavcodec/idctdsp.c", unit)
    subprocess.run(["git", "apply", "--include=libavcodec/idctdsp.c", HERE / "ffmpeg.patch"],
                   cwd=work, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(work.parent)}, check=True)
    source = work / "adapter.c"
    source.write_text('#define CONFIG_LIBVIVE_IDCTDSP 1\n'
                      '#define ff_idctdsp_init checked_idctdsp_init\n'
                      '#define ff_init_scantable_permutation checked_permutation\n'
                      '#define ff_permute_scantable checked_scan\n'
                      '#define ff_put_pixels_clamped_c checked_put_pixels\n'
                      '#define ff_add_pixels_clamped_c checked_add_pixels\n'
                      '#include "libavcodec/idctdsp.c"\n')
    exe = work / "idct-check"
    cmd = client_link(stock)
    cmd[cmd.index("ffprobe_g")] = str(exe)
    cmd[1:1] = ["-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec", "-I.", "-Isrc", "-Isrc/libavcodec",
                "-I" + str(link), source, HERE / "check.c", link / "libvive_idctdsp.a"]
    subprocess.run(cmd, cwd=stock, check=True)
    subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "link", "work"):
        p.add_argument("--" + arg, type=Path, required=True)
    a = p.parse_args()
    compare(a.stock.resolve(), a.link.resolve(), a.work.resolve())
