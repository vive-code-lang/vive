"""Issue the original checked rows and relink FFmpeg's actual registrations."""
import gzip
import json
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from urllib.request import urlretrieve

HERE = Path(__file__).resolve().parent
RESERVATIONS = HERE.parents[1]
ROOT = HERE.parents[5]
sys.path[:0] = [str(ROOT), str(RESERVATIONS.parent), str(ROOT / "ports/ffmpeg")]
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from reservation_products import sdk
from reservation_products.prepare import issuer_lock, source_patches
from reservation_products.video import build as video
from bsf import annexb_build

REVISIONS = {**video.REVISIONS, "public375": "3753275b06d92ad42bcf0e3e60f1854d1f11c82a"}
GROUPS = {"rows.vive": ("rgb10_geometry", "rgb10_plane_offset", "rgb10_decode_row", "rgb10_encode_row", "rgb10_copy_sample"),
          "frame.vive": ("rgb10_decode_frame", "rgb10_encode_frame"),
          "../encode_buffer/packet.vive": ("encode_packet_padding",)}
COMMON = ["--disable-everything", "--disable-autodetect", "--disable-network", "--disable-doc",
          "--disable-debug", "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe",
          "--enable-protocol=file,pipe", "--enable-decoder=r210,r10k,avrp,rawvideo",
          "--enable-encoder=r210,r10k,avrp,rawvideo,wrapped_avframe", "--enable-demuxer=avi,mov,rawvideo",
          "--enable-muxer=avi,mov,rawvideo,framecrc,data", "--enable-filter=scale,format"]


def issuer(args, role):
    supplied = getattr(args, role + "_core")
    if supplied:
        return supplied.resolve()
    project = args.cache / "issuers" / role
    core = project / "core"
    with issuer_lock(project):
        if not (core / ".lake/build/bin/nativeC").is_file():
            if role == "frozen":
                directory = RESERVATIONS / "issuers"
                record = json.loads((directory / "918b011b.json").read_text())
                stage_snapshot(args.repo, project.parent, project.name, record["base"], record,
                               with_ffmpeg=False, patches=source_patches(directory, record))
            else:
                project.mkdir(parents=True, exist_ok=True)
                with tempfile.TemporaryFile() as archive:
                    subprocess.run(["git", "-C", args.repo, "archive", REVISIONS[role], "core"],
                                   stdout=archive, check=True)
                    archive.seek(0)
                    subprocess.run(["tar", "-xf", "-", "-C", project], stdin=archive, check=True)
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    return core


def upstream(args, origin):
    supplied = getattr(args, origin + "_build")
    if supplied:
        build = supplied.resolve()
        return (build / "src").resolve(), build
    name, url = {"official": ("ffmpeg-8.1.1.tar.xz", "https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz"),
                 "git": ("n8.1.1.tar.gz", "https://github.com/FFmpeg/FFmpeg/archive/refs/tags/n8.1.1.tar.gz")}[origin]
    archive = args.cache / name
    if not archive.is_file():
        partial = archive.with_suffix(".part")
        urlretrieve(url, partial)
        partial.replace(archive)
    return sdk.configured(args.cache / "ffmpeg" / origin, archive, args.cc, COMMON, args.jobs)


def rows(args, role, variant):
    directory = args.cache / "providers" / role / variant
    archive = directory / "link/libvive_rgb10.a"
    if archive.is_file(): return archive
    core = issuer(args, role)
    tree = directory / "project"
    shutil.copytree(HERE / "source", tree, dirs_exist_ok=True)
    port = tree / "ports/ffmpeg/rgb10"
    variants = json.loads(gzip.decompress((HERE / "row-sources.json.gz").read_bytes()))
    (port / "rows.vive").write_text(variants[variant])
    if role == "after":
        for file in tree.rglob("*.vive"):
            file.write_text("".join(line for line in file.read_text().splitlines(True)
                                    if line.strip() != "import storage"))
    return annexb_build.library(port, archive.parent, core, core / ".lake/build/bin/nativeC",
                                args.cc, (), False, GROUPS, "rgb10.h", "VIVE_RGB10_LOCAL",
                                extra_headers=(port.parent / "avutil/overlap_view.h",))


def replace_members(original, replacements, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(original, destination)
    subprocess.run(["ar", "rcs", destination, *replacements], check=True)
    return destination


def c_rows(args, flavor="c-rows"):
    original = rows(args, "after", "compact")
    out = args.cache / "providers/after" / flavor
    archive = out / original.name
    if archive.is_file(): return archive
    out.mkdir(parents=True, exist_ok=True)
    replacements = []
    for direction in ("decode", "encode"):
        name = f"vive_rgb10_{direction}_row"
        unit = (original.parent / (name + ".c")).read_text()
        body = re.search(r"^static inline bool vv_p_1\(([^\n]+)\) \{$", unit, re.M)
        if not body:
            raise ValueError(f"The selected compiler did not emit the separate {direction}_samples procedure")
        depth = 1
        end = body.end()
        while depth:
            depth += (unit[end] == "{") - (unit[end] == "}")
            end += 1
        args_tail = ", a7, a8, a9" if direction == "decode" else ""
        call = f"rgb10_c_{direction}(a0.data, a1.data, a2.data, a3.data, a4, a5, a6{args_tail});"
        edited = f"static inline bool vv_p_1({body[1]}) {{\n  {call}\n  return true;\n}}"
        file = out / (name + ".c")
        file.write_text('#include "numeric_rows.h"\n' + unit[:body.start()] + edited + unit[end:])
        obj = file.with_suffix(".o")
        defines = {"c-rows": [], "c-words": ["-DRGB10_NATIVE_WORDS=1"],
                   "c-fixed": ["-DRGB10_NATIVE_WORDS=1", "-DRGB10_FIXED_SHIFTS=1"]}[flavor]
        subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", *defines, "-I", HERE, "-I", issuer(args, "after") / "runtime",
                        "-include", original.parent / "rgb10.h", "-c", file, "-o", obj], check=True)
        replacements.append(obj)
    return replace_members(original, replacements, archive)


def local_rows(args):
    archive = rows(args, "frozen", "released")
    directory = archive.parent.parent / "local"
    header = directory / "rgb10_adapter.h"
    if header.is_file(): return directory
    directory.mkdir(parents=True, exist_ok=True)
    port = archive.parent.parent / "project/ports/ffmpeg/rgb10"
    for name in ("rgb10.h", "rgb10_adapter.h", "overlap_view.h"):
        shutil.copyfile(archive.parent / name, directory / name)
    spec = spec_from_file_location("rgb10_historical_local_exports", port.parent / "avutil/local_exports.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    core = issuer(args, "frozen")
    module.embed_exports(header, core / ".lake/build/bin/nativeC", core / "runtime",
                         "VIVE_RGB10_LOCAL", "rgb10.h", [(port / path, roots, True) for path, roots in GROUPS.items()])
    return directory


def native_adapter(args, origin, source, build, local=None):
    out = args.cache / "sdk-objects" / origin
    if local: out = out / "frozen-local"
    overlay = out / "source"
    relative = ["r210dec", "r210enc", "encode"]
    products = [out / (n + ".o") for n in relative]
    if all(p.is_file() for p in products): return products
    (overlay / "libavcodec").mkdir(parents=True, exist_ok=True)
    for file in [*(n + ".c" for n in relative), "encode.h"]:
        shutil.copyfile(source / "libavcodec" / file, overlay / "libavcodec" / file)
    ports = HERE / "source/ports/ffmpeg"
    video.apply(overlay, ports / "encode_buffer/ffmpeg.patch", ["encode"], ["encode.h"])
    video.apply(overlay, ports / "rgb10/ffmpeg.patch", ["r210dec", "r210enc"])
    for n, obj in zip(relative, products):
        video.compile_unit(build, source, n, overlay / "libavcodec" / (n + ".c"), obj,
                           [overlay / "libavcodec", *([local] if local else []), ports / "rgb10", ports / "avutil"], ["CONFIG_LIBVIVE_RGB10"])
    return products


def product(args, origin, source, build, linker, adapter, arm, archive, client, width, height):
    folder = args.cache / "products" / origin / f"{width}x{height}"
    output = folder / arm / client
    if output.is_file(): return output
    output.parent.mkdir(parents=True, exist_ok=True)
    obj = folder / (client + ".o")
    if not obj.exists():
        source_name = "resident" if client in ("clock", "profile") else client
        flags = ["-DRESIDENT_TIMING=1"] if client == "clock" else []
        subprocess.run([args.cc, "-O2", "-D_GNU_SOURCE", f"-DRGB10_WIDTH={width}",
                        f"-DRGB10_HEIGHT={height}", *flags, "-I", build, "-I", source,
                        "-c", HERE / (source_name + ".c"), "-o", obj], check=True)
    video.link(build, linker, adapter if archive else [], [archive] if archive else [], output, client=obj)
    return output
