"""Build the checked packet filters used by upstream FFmpeg."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
POLICIES = ("bsf_chomp", "bsf_prefix", "bsf_prepend")
SUBTITLES = ("bsf_movtext_slice", "bsf_textmov_write")
FILTERS = ("bsf_filter_chomp", "bsf_filter_dump", "bsf_filter_mov2text", "bsf_filter_text2mov", "bsf_filter_transform", "bsf_filter_imx")
MODULES = {"packet.vive": POLICIES, "movsub.vive": SUBTITLES, "custody.vive": FILTERS, "adts.vive": ("bsf_adts_plan",),
           "core_audio.vive": ("bsf_dts_core", "bsf_eac3_core"), "imx.vive": ("bsf_imx_write",)}
ENTRIES = tuple(name for entries in MODULES.values() for name in entries)


def library(directory, native, cc, runtime=None):
    runtime = runtime or Path(native).resolve().parents[3] / "runtime"
    objects = []
    for module, entries in MODULES.items():
        source = HERE / module
        trust = ["--trust-foreign-module", source] if entries == FILTERS else []
        for name in entries:
            c = directory / (name + ".c")
            with c.open("w") as output:
                subprocess.run([native, "export", source, name, "vive_" + name, *trust], stdout=output, check=True)
            obj = c.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", c, "-o", obj], check=True)
            objects.append(obj)
    subprocess.run(["ar", "rcs", directory / "libvive_bsf.a", *objects], check=True)


def registered(a):
    sys.path.insert(0, str(HERE.parent))
    from upstream.build import prepare
    base, core = a.out.resolve(), a.core.resolve()
    base.mkdir(parents=True, exist_ok=True)
    src, target = base / ("src-" + a.mode), base / a.mode
    prepare(src, a.archive.resolve())
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(base))
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug", "--disable-ffplay",
             "--enable-version3", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe",
             "--enable-demuxer=data,mov,srt,aac,dts,eac3", "--enable-muxer=data,ipod,dts,eac3",
             "--enable-decoder=mpeg4,mpeg2video,movtext,srt,subrip,aac,dca,eac3", "--enable-parser=aac,dca,ac3",
             "--enable-bsf=chomp,dump_extradata,mov2textsub,text2movsub,aac_adtstoasc,dca_core,eac3_core,imx_dump_header", "--cc=" + a.cc]
    if a.mode == "vive":
        link = base / "link"
        link.mkdir(exist_ok=True)
        library(link, core / ".lake/build/bin/nativeC", a.cc, core / "runtime")
        patch = HERE / "ffmpeg.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        flags += ["--enable-libvive-bsf", "--extra-ldflags=-L" + str(link),
                  "--extra-cflags=-I" + str(HERE) + (" -DVIVE_BSF_CUSTODY_TESTS" if a.test_hooks else "")]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", "-j" + str(a.jobs), "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)


if __name__ == "__main__":
    repo = HERE.parents[2]
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--mode", choices=("stock", "vive"), required=True)
    p.add_argument("--core", type=Path, default=repo / "core")
    p.add_argument("--archive", type=Path, default=repo / ".research-cache/ffmpeg/n8.1.1.tar.gz")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--test-hooks", action="store_true")
    p.add_argument("-j", "--jobs", type=int, default=6)
    registered(p.parse_args())
