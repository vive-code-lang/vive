#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Prepare independently registered FFmpeg 8.1.1 JPEG and H.264 motion products."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import difflib
import json
import io
import tarfile
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
CORE_SOURCE = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
FAMILIES = ("jpegls_sample", "jpegls_state", "jpegls_golomb")
PRODUCTS = ("jls-stock", "jpeg-stock", "jpeg-tables", "jpeg-ordinary", "jpeg-full",
            *(f"{family}-{arm}" for family in FAMILIES for arm in ("external", "local")),
            "h264-stock", "h264-luma-scalar", "h264-luma-packed", "h264-luma-selected",
            "h264-chroma-scalar", "h264-chroma-selected", "charls")


def freeze_sources(repo, destination):
    destination.mkdir(parents=True,exist_ok=True)
    marker=destination/"PUBLIC_SOURCE_REVISION"
    if marker.is_file() and marker.read_text().strip()==CORE_SOURCE:
        return destination
    directories=["ports/ffmpeg/"+n for n in ("upstream","bsf","h264_mc_luma","h264_mc_chroma",
                 "mjpeg/mjpeg_tables","mjpeg/jpegls_sample","mjpeg/jpegls_state","mjpeg/jpegls_golomb")]
    directories+=["core/runtime","core/std"]
    names=subprocess.check_output(["git","-C",repo,"ls-tree","-r","--name-only",CORE_SOURCE,"--",*directories],text=True).splitlines()
    files=[n for n in names if n.endswith((".py",".c",".h",".vive",".patch"))]
    files+=["ports/ffmpeg/native_exports.py","ports/ffmpeg/reference.py","ports/ffmpeg/avutil/local_exports.py",
            "ports/ffmpeg/avutil/local_exports.h","ports/ffmpeg/tests/upstream/qoi_callbacks.py"]
    data=subprocess.check_output(["git","-C",repo,"archive",CORE_SOURCE,*files])
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(destination,filter="data")
    marker.write_text(CORE_SOURCE+"\n")
    return destination


def checked_block(source, feature):
    """Return the selected and native alternatives of one pinned mjpegdec.c conditional."""
    at = source.index(feature)
    start = source.rindex("#if CONFIG_LIBVIVE_MJPEG_TABLES", 0, at)
    lines = source[start:].splitlines(keepends=True)
    depth, middle, end, pos = 0, None, None, start
    for line in lines:
        if line.startswith(("#if ", "#ifdef ", "#ifndef ")):
            depth += 1
        elif line.startswith("#else") and depth == 1:
            middle = pos
        elif line.startswith("#endif"):
            depth -= 1
            if not depth:
                end = pos + len(line)
                break
        pos += len(line)
    if middle is None or end is None:
        raise ValueError(f"missing native alternative for {feature}")
    header = source.index("\n", start) + 1
    return start, end, source[header:middle], source[source.index("\n", middle)+1:pos]


def jpeg_control(port, upstream, label):
    """Reconstruct the two published earlier callback selections from the complete registration."""
    with tempfile.TemporaryDirectory() as td:
        tree = Path(td)
        (tree / "libavcodec").mkdir()
        for name in ("configure", "libavcodec/mjpegdec.c"):
            shutil.copyfile(upstream / name, tree / name)
        original = (upstream / "libavcodec/mjpegdec.c").read_text()
        patch = (port / "ffmpeg.patch").read_text()
        subprocess.run(["patch", "--silent", "-p1", "-i", port / "ffmpeg.patch"], cwd=tree, check=True)
        body = (tree / "libavcodec/mjpegdec.c").read_text()
    disabled = ["vive_jpeg_restart("]
    if label == "jpeg-tables":
        disabled.extend(["vive_jpeg_find_marker(", "vive_jpeg_unescape_ls("])
    for feature in disabled:
        begin, end, _, fallback = checked_block(body, feature)
        body = body[:begin] + fallback + body[end:]
    if label == "jpeg-ordinary":
        begin, end, checked, fallback = checked_block(body, "vive_jpeg_unescape_ls(")
        # The preceding product uses checked ordinary scan unescaping and FFmpeg's native JPEG-LS path.
        left = checked.index("    bool ok = ")
        right = checked.index("    if (!ok)", left)
        checked = checked[:left] + (
            "    bool ok = vive_jpeg_unescape(buf_ptr, n, s->buffer, n + AV_INPUT_BUFFER_PADDING_SIZE,\n"
            "                                 AV_INPUT_BUFFER_PADDING_SIZE, &used, &written);\n") + checked[right:]
        body = body[:begin] + "#if CONFIG_LIBVIVE_MJPEG_TABLES\n    if (!s->ls) {\n" + checked + (
            "    } else\n#endif\n    {\n") + fallback + "    }\n" + body[end:]
    prefix = patch.split("--- a/libavcodec/mjpegdec.c", 1)[0]
    selected = "".join(difflib.unified_diff(original.splitlines(True), body.splitlines(True),
                      fromfile="a/libavcodec/mjpegdec.c", tofile="b/libavcodec/mjpegdec.c"))
    (port / "ffmpeg.patch").write_text(prefix + selected)


def overlay(args, label, family):
    tree = args.cache / "sources" / label
    ffmpeg = tree / "ports/ffmpeg"
    target = ffmpeg / family
    target.mkdir(parents=True, exist_ok=True)
    for name in ("upstream", "bsf", "avutil", "native_exports.py"):
        dest = ffmpeg / name
        if not dest.exists():
            dest.symlink_to(args.repo / "ports/ffmpeg" / name, target_is_directory=not name.endswith(".py"))
    if not (tree / "core").exists():
        (tree / "core").symlink_to(args.repo / "core", target_is_directory=True)
    source = args.repo / "ports/ffmpeg" / family
    for file in source.iterdir():
        if file.is_file() and file.suffix in (".py", ".vive", ".patch", ".h", ".c"):
            shutil.copyfile(file, target / file.name)
    if label.startswith("jpeg-"):
        jpeg_control(target, args.ffmpeg_source, label)
    else:
        operation = label.rsplit("-", 1)[1]
        subprocess.run(["patch", "--silent", "-p1", "-i", HERE/"controls"/f"{family}-{operation}.patch"],
                       cwd=target, check=True)
    return target


def build(args, label):
    out = args.cache / label
    out.mkdir(parents=True, exist_ok=True)
    port = args.repo / "ports/ffmpeg"
    core = args.core
    flags = ["--out", out, "--archive", args.archive, "--cc", args.cc, "-j", str(args.jobs)]
    with (out / "build.log").open("w") as log:
        def run(argv):
            subprocess.run(list(map(str, argv)), stdout=log, stderr=subprocess.STDOUT, check=True)
        if label == "charls":
            if not args.charls_source:
                raise ValueError("charls requires --charls-source pointing to CharLS 2.4.2")
            run(["cmake", "-S", args.charls_source, "-B", out / "build", "-DCMAKE_BUILD_TYPE=Release",
                 "-DCHARLS_BUILD_TESTS=OFF", "-DCHARLS_BUILD_SAMPLES=OFF", "-DBUILD_SHARED_LIBS=OFF",
                 "-DCMAKE_CXX_COMPILER=" + args.cxx])
            run(["cmake", "--build", out / "build", "-j", str(args.jobs)])
            archive = next((out / "build").rglob("libcharls.a"))
            run([args.cxx, "-O3", "-std=c++17", "-I", args.charls_source / "include",
                 port/"mjpeg/jpegls_sample/charls_bench.cpp", archive, "-o", out/"client"])
        elif label == "h264-stock":
            run([sys.executable, port/"upstream/h264_idct_build.py", "--mode", "stock", *flags,
                 "--native-c", args.native_c])
        elif label.startswith("h264-"):
            _, kind, arm = label.split("-")
            family = "h264_mc_" + kind
            selected = port / family if arm == "selected" else overlay(args, label, family)
            runtime_args = ["--core", core] if kind == "luma" else ["--runtime", core/"runtime"]
            run([sys.executable, selected/"native_build.py", *flags, "--native-c", args.native_c, *runtime_args])
        else:
            if label == "jls-stock":
                source, mode, local = port/"mjpeg/jpegls_state", "stock", False
            elif label.startswith("jpeg-"):
                source = port/"mjpeg/mjpeg_tables" if label in ("jpeg-stock", "jpeg-full") else overlay(args,label,"mjpeg/mjpeg_tables")
                mode = "stock" if label == "jpeg-stock" else "vive"
                local = mode == "vive"
            else:
                family, arm = label.split("-")
                source, mode, local = port/"mjpeg"/family, "vive", arm == "local"
            run([sys.executable, source/"build.py", mode, *flags, "--native", args.native_c, "--core", core,
                 *(["--local-exports"] if local else [])])
    receipt = {"product": label, "ffmpeg": FFMPEG, "public_port_source": CORE_SOURCE,
               "compiler": str(args.native_c), "cc": args.cc, "source_control":
               {"h264-luma-scalar": "870fa66cc", "h264-luma-packed": "babc3a51a",
                "h264-chroma-scalar": "retained 6036-byte scalar chroma source in provenance.json",
                "jpeg-tables": "registered bounded marker lengths, quantization and Huffman tables",
                "jpeg-ordinary": "bounded tables plus registered marker and ordinary entropy scan"}.get(label, "public registration")}
    (out/"product.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(f"{label} ready", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("products", nargs="*", metavar="PRODUCT")
    p.add_argument("--stage-sources",type=Path,help="export the pinned public Git source and stop")
    p.add_argument("--snapshot",type=Path,help="use a portable directory produced by --stage-sources")
    p.add_argument("--cache", type=Path)
    p.add_argument("--archive", type=Path, help="FFmpeg n8.1.1 source tarball")
    p.add_argument("--ffmpeg-source", type=Path)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--core", type=Path, help="compiler-matched runtime source directory")
    p.add_argument("--native-c", type=Path)
    p.add_argument("--charls-source", type=Path)
    p.add_argument("--cc", default="clang")
    p.add_argument("--cxx", default="clang++")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--parallel", type=int, default=2)
    args = p.parse_args()
    if args.stage_sources:
        freeze_sources(args.repo.resolve(),args.stage_sources.resolve());return
    if set(args.products)-set(PRODUCTS):
        p.error("unknown product; choose from "+", ".join(PRODUCTS))
    if any(getattr(args,n) is None for n in ("cache","archive","ffmpeg_source","core","native_c")):
        p.error("building requires --cache, --archive, --ffmpeg-source, --core and --native-c")
    for name in ("cache","archive","repo","core","native_c","ffmpeg_source","charls_source"):
        value = getattr(args,name)
        if value is not None:
            setattr(args,name,value.resolve())
    if args.snapshot:
        args.repo=args.snapshot.resolve()
        if (args.repo/"PUBLIC_SOURCE_REVISION").read_text().strip()!=CORE_SOURCE:
            p.error("the portable source tree must be produced by --stage-sources")
    else:
        args.repo=freeze_sources(args.repo,args.cache/("public-"+CORE_SOURCE[:9]))
    if (args.ffmpeg_source / "RELEASE").read_text().strip() != "8.1.1":
        p.error("--ffmpeg-source must contain FFmpeg 8.1.1")
    with ThreadPoolExecutor(max_workers=args.parallel) as pool:
        list(pool.map(lambda label: build(args,label), args.products or PRODUCTS))


if __name__ == "__main__":
    main()
