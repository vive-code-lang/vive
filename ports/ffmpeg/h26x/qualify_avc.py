"""Build one FFmpeg with the registered AVC decoder, parser, and bitstream providers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
from upstream import media_build as media
from upstream.provider_install import INCLUDE, install


# These codec services are shared with other formats but participate in AVC.
SHARED = {
    "libavcodec/aom_film_grain", "libavcodec/atsc_a53", "libavcodec/cabac", "libavcodec/cbs",
    "libavcodec/error_resilience", "libavcodec/golomb", "libavcodec/h274", "libavcodec/itut35",
    "libavcodec/mpegutils", "libavcodec/startcode", "libavcodec/utils", "libavcodec/pthread_frame",
    "libavcodec/parser", "libavcodec/bsf", "libavcodec/bsf/extract_extradata",
    "libavcodec/bsf/remove_extradata", "libavcodec/bsf/filter_units",
    "libavcodec/bsf/trace_headers", "libavcodec/videodsp", "libavformat/rawdec",
}
LEGACY = ("nal", "h264-idct", "h264-pred", "h264-cavlc", "h264-mc-chroma", "bsf")
COMPONENTS = (
    "--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
    "--enable-network", "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe",
    "--enable-version3", "--enable-zlib", "--enable-protocol=file,pipe,rtp,udp",
    "--enable-demuxer=h264,mov,mpegts,nut,matroska,flv,mxf,rtp,sdp,data",
    "--enable-muxer=h264,mov,mp4,mpegts,matroska,nut,rtp,rawvideo,framecrc,framemd5,data",
    "--enable-decoder=h264,rawvideo,pcm_s16le,pcm_s24le,aac,mp3", "--enable-parser=h264,aac",
    "--enable-encoder=rawvideo,wrapped_avframe,pcm_s16le", "--enable-filter=scale,format,null,select,aresample",
    "--enable-bsf=null,h264_mp4toannexb,h264_metadata,h264_redundant_pps,filter_units,"
    "trace_headers,extract_extradata,remove_extradata,dts2pts",
)


def avc_unit(unit):
    return ("h264" in Path(unit).name and unit.startswith(("libavcodec/", "libavformat/"))) or unit in SHARED


def provider_plan():
    packages = [p for p in media.PACKAGES if avc_unit(p.caller)
                or any(avc_unit(unit) for unit, _ in p.additional_callers)
                or any(avc_unit(unit) for unit, _, _ in p.caller_features)]
    selected = set(LEGACY) | {p.feature for p in packages}
    features = {name: patch for name, patch in media.PATCHES.items() if name in selected}
    patches = [media.HERE / (path + ".patch") for path in features.values()]
    patches.extend(media.HERE / (fix + ".patch") for p in packages for fix in p.upstream_fixes)
    return packages, features, patches


def standalone_headers(link):
    # Keep relative project includes with the archives that consume them.
    # FFmpeg's private headers resolve in its configured include paths.
    directory = link / "standalone-headers"
    headers = [*media.HERE.glob("h264*.h"), *(PORT / "h264_entropy").glob("*.h"),
               *(PORT / "h264_mc_chroma").glob("*.h"), *(PORT / "bsf").glob("*.h")]
    public = link / "include"
    public.mkdir(exist_ok=True)
    for header in headers:
        relative = os.path.relpath(directory / header.relative_to(PORT), public)
        (public / header.name).write_text(f'#include "{relative}"\n')
    installed = set()
    while headers:
        source = headers.pop().resolve()
        if source in installed:
            continue
        installed.add(source)
        target = directory / source.relative_to(PORT)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        headers.extend(path for match in INCLUDE.finditer(source.read_text())
                       if (path := source.parent / match[2]).is_file())


def archives(out, args, packages):
    # A fresh include and archive set prevents old providers leaking into a rebuild.
    d = Path(tempfile.mkdtemp(prefix="archives-", dir=out))
    for build in (media.nal_library, media.idct_library, media.pred_library, media.chroma_library):
        build(d, args.native, args.cc)
    media.cavlc_archive(args.native, media.ROOT / "core/runtime", args.cc, d)
    media.bsf_library(d, args.native, args.cc, media.ROOT / "core/runtime")
    install(packages, PORT, d, args.native, args.cc, media.ROOT / "core/runtime", args.jobs)
    standalone_headers(d)
    return d


def roots(target, mode, patches):
    callers = [unit for unit in media.CALLERS if avc_unit(unit)]
    imports = media.symbols(target, mode, callers=callers, patches=patches)
    (target.parent / f"{mode}-roots.json").write_text(json.dumps(imports, indent=2) + "\n")
    return imports


def build(args, packages, features, patches, mode):
    out = args.out
    src, target = out / ("src-" + mode), out / mode
    media.prepare(src, args.archive)
    target.mkdir(exist_ok=True)
    flags = [*COMPONENTS, "--cc=" + args.cc]
    if args.videotoolbox:
        flags += ["--enable-videotoolbox", "--enable-hwaccel=h264_videotoolbox", "--enable-filter=hwdownload"]
    if mode == "vive":
        media.apply_patches(out / "src-stock", src, out, features=features, patches=patches)
        link = archives(out, args, packages)
        headers = (link / "provider-headers", link / "include", link)
        flags.extend("--enable-libvive-" + name for name in features)
        flags += ["--extra-cflags=" + " ".join("-I" + str(d) for d in headers),
                  "--extra-ldflags=-L" + str(link)]
        (out / "candidate-archives.txt").write_text(str(link) + "\n")
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
    with (out / f"{mode}-build.log").open("w") as log:
        subprocess.run([src / "configure", *flags], cwd=target, env=env,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
        subprocess.run(["make", f"-j{args.jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    return roots(target, mode, patches)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--archive", required=True, type=Path)
    p.add_argument("--mode", choices=("both", "stock", "vive"), default="both")
    p.add_argument("--native", type=Path, default=media.ROOT / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("-j", dest="jobs", type=int, default=os.cpu_count() or 1)
    p.add_argument("--videotoolbox", action="store_true")
    args = p.parse_args()
    args.out, args.archive, args.native = (v.resolve() for v in (args.out, args.archive, args.native))
    args.out.mkdir(exist_ok=True, parents=True)
    media.prepare(args.out / "src-stock", args.archive)
    packages, features, patches = provider_plan()
    (args.out / "providers.json").write_text(json.dumps(features, indent=2) + "\n")
    modes = ("stock", "vive") if args.mode == "both" else (args.mode,)
    with ThreadPoolExecutor() as workers:
        jobs = {mode: workers.submit(build, args, packages, features, patches, mode) for mode in modes}
        for mode, job in jobs.items():
            imports = job.result()
            print(f"{mode}: {len(features)} selected providers, {len(imports)} AVC caller objects, "
                  f"{sum(map(len, imports.values()))} checked imports", flush=True)


if __name__ == "__main__":
    main()
