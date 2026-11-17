"""Build the checked raw writer and exercise it in an existing stock FFmpeg 8.1.1 tree."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.rational.build import recipe
from upstream.avclient import client_link
from rawformat.encode.fields import write_fields


REGISTRATION_CONTROLS = {
    "h264-filter": ('table h264_filter u8\n  ', '"h264_mp4toannexb"', '"null"'),
    "hevc-match": ('table hevc_match u8\n  ', '"non_annex_b"', '"always"'),
    "obu-options": ('table obu_options u8\n  ', '"td=insert"', '"td=remove"'),
    "default-codec": ("(rawvideo, 0, ", "13,", "33,"),
    "h261-default": ("(h261, 0, ", "3,", "33,"),
    "mjpeg-default": ("(mjpeg, 0, ", "7,", "33,"),
    "data-error": ('table data_error u8\n  ', '"invalid_argument"', '"invalid_data"'),
    "data-level": ('table data_level u8\n  ', '"error"', '"warning"'),
    "rawvideo-extension": ('(rawvideo, "raw video", ', '"yuv,rgb"', '"viveraw,rgb"'),
    "h261-mime": ('(h261, "raw H.261", "h261", ', '"video/x-h261"', '"video/x-vive-h261"'),
}


def library(out, core, cc, source=None, registration=None, *, native=None):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_rawenc.h", "rawenc_vive.h"):
        shutil.copyfile(HERE / name, out / name)
    module = (source or HERE / "write.vive").resolve()
    names = ("rawenc_packet", "rawenc_write_range", "rawenc_data_streams",
             "rawenc_filter", "rawenc_adx_trailer")
    exports = [arg for name in names for arg in (name, "vive_" + name)]
    native = native or core / ".lake/build/bin/nativeC"
    write_fields(out / "vive_raw_fields.h", native, registration or HERE / "registration.vive")
    subprocess.run([native, "export-many", module, out, *exports,
                    "--trust-foreign-module", module], check=True,
                   env=os.environ | {"VIVE_STDLIB": str(core / "std")})
    objects = []
    for name in names:
        path = out / (name + ".o")
        subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-I", core / "runtime",
                        "-c", out / ("vive_" + name + ".c"), "-o", path], check=True)
        objects.append(path)
    archive = out / "libvive_rawenc.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def programs(stock, out, core, cc, registration=None):
    stock_cli = out / "stock/ffmpeg"
    stock_cli.parent.mkdir(parents=True, exist_ok=True)
    if not stock_cli.exists():
        stock_cli.symlink_to(stock / "ffmpeg")

    original = recipe(stock, "libavformat/libavformat.a", "ffmpeg_g", " -o ffmpeg_g ")
    client = client_link(stock)
    packet = [*client[:1], "-I.", "-Isrc", HERE / "roles/packet.c", *client[1:]]
    wrapper = [*client[:1], "-I.", "-Isrc", HERE / "roles/avs3_container.c", *client[1:]]

    def link(args, filename, libs=()):
        cmd = list(args)
        cmd[cmd.index("-o") + 1] = filename
        if libs:
            idx = cmd.index("-lavformat")
            cmd[idx:idx+1] = libs
        subprocess.run(cmd, cwd=stock, check=True)

    link(packet, out / "packets-stock")
    link(wrapper, out / "avs3-wrap")
    lib = library(out / "link", core, cc, registration=registration)
    src = (stock / "src").resolve()
    overlay = out / "source"
    unit = Path("libavformat/rawenc.c")
    target = overlay / unit
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src / unit, target)
    subprocess.run(["git", "apply", "--include=libavformat/rawenc.c", HERE / "ffmpeg.patch"],
                   cwd=overlay, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}, check=True)
    (out / "config.h").write_text((stock / "config.h").read_text() + "\n#define CONFIG_LIBVIVE_RAWENC 1\n")
    obj = out / "rawenc.o"
    compile_unit = recipe(stock, "src/libavformat/rawenc.c", "libavformat/rawenc.o",
                          " -o libavformat/rawenc.o ")
    for i, arg in enumerate(compile_unit):
        if arg.endswith("/rawenc.c"):
            compile_unit[i] = target
        elif arg.endswith("/rawenc.d"):
            compile_unit[i] = out / "rawenc.d"
    compile_unit[compile_unit.index("-o") + 1] = obj
    compile_unit[1:1] = ["-I", out, "-I", out / "link", "-I", src / "libavformat"]
    subprocess.run(compile_unit, cwd=stock, check=True)
    format_lib = out / "libavformat.a"
    shutil.copyfile(stock / "libavformat/libavformat.a", format_lib)
    subprocess.run(["ar", "rcs", format_lib, obj], check=True)

    selected = out / "vive/ffmpeg"
    selected.parent.mkdir(exist_ok=True)
    link(original, selected, [format_lib, lib])
    link(packet, out / "packets-vive", [format_lib, lib])
    text = (HERE / "write.vive").read_text()
    source = out / "control/write.vive"
    source.parent.mkdir(exist_ok=True)
    old = "  set offset 0\n  call rawenc_write_range pkt io offset n written ?"
    new = ("  set offset 0\n  eq n 0 -> write trim\ntrim: set offset 1\n"
           "  sub n n 1\nwrite: call rawenc_write_range pkt io offset n written ?")
    if text.count(old) != 1:
        raise ValueError("could not locate the packet transfer in the checked writer")
    source.write_text(text.replace(old, new))
    control = library(source.parent, core, cc, source, registration)
    link(original, out / "ffmpeg-control", [format_lib, control])
    link(packet, out / "packets-control", [format_lib, control])
    subprocess.run([cc, "-std=c11", "-O2", "-I", out / "link", HERE / "range.c", lib,
                    "-o", out / "range"], check=True)
    subprocess.run([out / "range"], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--stock-build", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--control", choices=REGISTRATION_CONTROLS)
    args = p.parse_args()
    registration = None
    if args.control:
        args.out.mkdir(parents=True, exist_ok=True)
        registration = args.out / "registration.vive"
        source = (HERE / "registration.vive").read_text()
        prefix, before, after = REGISTRATION_CONTROLS[args.control]
        if source.count(prefix + before) != 1:
            raise ValueError(f"{args.control}: expected one registration row to mutate")
        registration.write_text(source.replace(prefix + before, prefix + after))
    if args.stock_build:
        programs(args.stock_build.resolve(), args.out.resolve(), args.core.resolve(), args.cc, registration)
    else:
        library(args.out.resolve(), args.core.resolve(), args.cc, registration=registration)
