"""Build the stock and Surface-backed FFmpeg HEVC software profile and run upstream FATE."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
from upstream import media_build as media
from h26x.decoder_fate import run_fate
from upstream.provider_install import install


COMPONENTS = (
    "--disable-everything", "--disable-autodetect", "--disable-network", "--disable-doc",
    "--disable-debug", "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", "--enable-version3",
    "--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,mpegts",
    "--enable-muxer=hevc,mov,mp4,framecrc,framemd5,rawvideo", "--enable-protocol=file,pipe,concat",
    "--enable-encoder=rawvideo,wrapped_avframe,pcm_s16le", "--enable-filter=scale,format,anull,null,setpts",
    "--enable-bsf=hevc_metadata,hevc_mp4toannexb,extract_extradata,dts2pts",
)

# These shared services are exercised by HEVC pictures, parameter sets, public
# APIs and FATE's packet, metadata and container round trips. A service only
# selects a provider when this configuration actually builds its object.
SHARED = {
    "libavcodec/aom_film_grain", "libavcodec/atsc_a53", "libavcodec/cabac", "libavcodec/decode",
    "libavcodec/dovi_rpu", "libavcodec/dovi_rpudec", "libavcodec/dynamic_hdr_vivid",
    "libavcodec/golomb", "libavcodec/h2645_parse", "libavcodec/h2645_sei", "libavcodec/h2645_vui",
    "libavcodec/h264_parse", "libavcodec/h264_ps", "libavcodec/h265_profile_level",
    "libavcodec/h274", "libavcodec/parser", "libavcodec/pthread_frame", "libavcodec/startcode",
    "libavcodec/utils", "libavcodec/videodsp",
    "libavcodec/bsf/dts2pts", "libavcodec/bsf/extract_extradata", "libavcodec/bsf/hevc_mp4toannexb",
    "libavformat/cbs", "libavformat/concat", "libavformat/dovi_isom", "libavformat/evc", "libavformat/file",
    "libavformat/nal", "libavformat/rawdec", "libavformat/vvc",
    "libavutil/display", "libavutil/dovi_meta", "libavutil/film_grain_params", "libavutil/hdr_dynamic_metadata",
    "libavutil/imgutils", "libavutil/md5", "libavutil/mem", "libavutil/rational",
    "libavutil/stereo3d", "libavutil/timecode", "libavutil/timecode_internal",
}
# This descriptor belongs to HEVC carriage in the shared MPEG-TS demuxer.
CARRIAGE = {"dovi-ts"}


def software_unit(unit):
    return (unit in SHARED or unit.startswith(("libavcodec/hevc/", "libavcodec/cbs",
                                               "libavformat/hevc", "libavcodec/bsf/hevc")))


def declarations(package, config):
    """Installed roots per caller under this FFmpeg configuration."""
    def enabled(flags):
        names = (flags,) if isinstance(flags, str) else flags
        return all((f"#define {name.removeprefix('!')} 1" in config) != name.startswith("!") for name in names)

    callers = {}
    for unit, roots in ((package.caller, package.roots), *package.additional_callers):
        callers.setdefault(unit, set()).update(roots)
    callers[package.caller].update(root for flags, root in package.configured_roots if enabled(flags))
    for unit, flags, roots in package.caller_features:
        if enabled(flags):
            callers.setdefault(unit, set()).update(roots)
    return callers


def configuration(build):
    return {line for name in ("config.h", "config_components.h")
            for line in (build / name).read_text().splitlines()}


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def run_build(args, mode, flags):
    source, build = args.out / ("src-" + mode), args.out / mode
    build.mkdir(exist_ok=True)
    (build / "fftools/resources").mkdir(parents=True, exist_ok=True)
    log = args.out / (mode + "-build.log")
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(args.out)}
    with log.open("w") as output:
        for command in ([source / "configure", *COMPONENTS, "--cc=" + args.cc, *flags],
                        ["make", f"-j{args.jobs}", "ffmpeg", "ffprobe"]):
            rc = subprocess.run(command, cwd=build, env=env, stdout=output, stderr=subprocess.STDOUT).returncode
            if rc:
                raise RuntimeError(f"{command[0]} exited {rc} in {build}. See {log}")
    return build


def candidate(args, packages, features, patches):
    stock, src = args.out / "src-stock", args.out / "src-vive"
    media.prepare(src, args.archive)
    # Private include namespaces and provider archives must come from the same
    # generation, including on an incremental run with a different selection.
    link = Path(tempfile.mkdtemp(prefix="archives-", dir=args.out))
    with ThreadPoolExecutor() as pool:
        source = pool.submit(media.apply_patches, stock, src, args.out, features=features, patches=patches)
        media.nal_library(link, args.native, args.cc)
        install(packages, PORT, link, args.native, args.cc, media.ROOT / "core/runtime", args.jobs)
        source.result()
    flags = ["--enable-libvive-" + feature for feature in features]
    includes = (link / "provider-headers", link / "include", link, media.HERE)
    flags += ["--extra-cflags=" + " ".join("-I" + str(d) for d in includes), "--extra-ldflags=-L" + str(link)]
    return run_build(args, "vive", flags)


def check_imports(build, mode, packages, active):
    config = configuration(build)
    expected = {unit: set() for unit in active}
    expected["libavcodec/h2645_parse"].update(media.NAL_NAMES)
    for package in packages:
        for unit, roots in declarations(package, config).items():
            if unit in expected:
                expected[unit].update(roots)

    actual, differences = {}, {}
    for unit, roots in sorted(expected.items()):
        raw = subprocess.check_output(["nm", "-u", build / (unit + ".o")], text=True)
        names = {line.split()[-1].lstrip("_") for line in raw.splitlines() if line.split()}
        seen = {name.removeprefix("vive_") for name in names if name.startswith("vive_")}
        wanted = roots if mode == "vive" else set()
        actual[unit] = sorted("vive_" + name for name in seen)
        if wanted != seen:
            differences[unit] = {"missing": sorted(wanted - seen), "unexpected": sorted(seen - wanted)}
    path = build.parent / (mode + "-imports.json")
    save(build.parent / (mode + "-roots.json"), actual)
    save(path, {"objects": len(actual), "imports": sum(map(len, actual.values())),
                "differences": differences})
    if differences:
        raise RuntimeError(f"{mode} has unexpected callback imports in {', '.join(differences)}. See {path}")
    return sum(map(len, actual.values()))


def fate(args, build):
    return run_fate(build, args.out, args.samples, args.jobs, "hevc")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path, help="pinned FFmpeg 8.1.1 codeload archive")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--samples", type=Path, help="run HEVC FATE on both builds with this sample directory")
    parser.add_argument("--native", type=Path, default=media.ROOT / "core/.lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args()
    args.archive, args.out, args.native = (p.resolve() for p in (args.archive, args.out, args.native))
    if args.samples:
        args.samples = args.samples.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    media.prepare(args.out / "src-stock", args.archive)
    stock = run_build(args, "stock", [])
    built = {p.relative_to(stock).with_suffix("").as_posix() for p in stock.glob("lib*/**/*.o")}
    config = configuration(stock)
    packages = [p for p in media.PACKAGES if any(roots and unit in built and (software_unit(unit) or p.feature in CARRIAGE)
                for unit, roots in declarations(p, config).items())]
    selected = {"nal", *(p.feature for p in packages)}
    features = {f: path for f, path in media.PATCHES.items() if f in selected}
    patches = [media.HERE / (path + ".patch") for path in features.values()]
    patches += [media.HERE / (fix + ".patch") for p in packages for fix in p.upstream_fixes]
    callers = {"libavcodec/h2645_parse"}.union(*(declarations(p, config) for p in packages))
    active = callers & built
    save(args.out / "providers.json", {"ffmpeg": media.REVISION, "configure": COMPONENTS, "providers": features,
                                       "unbuilt_callers": sorted(callers - built)})
    check_imports(stock, "stock", packages, active)
    print(f"stock built; selected {len(features)} software providers", flush=True)
    with ThreadPoolExecutor() as pool:
        control = pool.submit(fate, args, stock) if args.samples else None
        vive = candidate(args, packages, features, patches)
        count = check_imports(vive, "vive", packages, active)
        print(f"{len(active)} caller objects, {count} checked imports", flush=True)
        if control:
            cases = fate(args, vive)
            if cases != control.result():
                raise RuntimeError("stock and Surface builds selected different HEVC FATE tests")
            print(f"{len(cases)} HEVC FATE cases passed on each build")


if __name__ == "__main__":
    main()
