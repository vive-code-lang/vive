"""Build and qualify the combined VVC software decoder against matched native FFmpeg."""
import argparse
from collections import defaultdict
import json
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
from shutil import copytree, ignore_patterns
import subprocess
import sys
import tempfile

PORT = Path(__file__).resolve().parents[1]
REPO = PORT.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h264_nal_build import NAMES as NAL_ROOTS, library as nal_library
from h26x.tests.vvc_conformance import decoded_references
from h26x.decoder_fate import run_fate
from h26x.vvc_cbs import chain
from h26x.vvc_resampling import check as resampling
from h26x.vvc_threads import check_lifecycle
from upstream.build import prepare
from upstream.media_build import PACKAGES, PATCHES, apply_patches, configure_providers, symbols
from upstream.provider_delivery import declaration
from upstream.provider_install import install

# Include the common decoding, framing and frame-storage services used by the
# native VVC graph. The CBS integration also exercises other codec grammars
# on the same parser, metadata and container paths.
SHARED = {
    "libavcodec/cabac", "libavcodec/golomb", "libavcodec/h2645_parse", "libavcodec/h2645_sei",
    "libavcodec/h2645_vui", "libavcodec/parser", "libavcodec/progressframe", "libavcodec/startcode",
    "libavcodec/videodsp", "libavutil/executor", "libavutil/imgutils", "libavutil/refstruct",
}


def software_unit(unit):
    return unit.startswith(("libavcodec/vvc/", "libavcodec/vvc_", "libavcodec/cbs_h266",
                            "libavcodec/bsf/vvc_", "libavformat/vvc")) or unit in SHARED


def software_features():
    selected = {"nal", "hevc-dsp", *chain.FEATURES}
    for package in PACKAGES:
        callers = (package.caller, *(name for name, _ in package.additional_callers),
                   *(name for name, _, _ in package.caller_features))
        if any(map(software_unit, callers)):
            selected.add(package.feature)
    return selected


FLAGS = (
    "--disable-everything", "--disable-autodetect", "--disable-network", "--disable-doc", "--disable-debug",
    "--disable-ffplay", "--disable-ffprobe", "--enable-ffmpeg", "--enable-version3",
    "--enable-parser=vvc,h264,hevc,av1,vp9", "--enable-decoder=vvc,h264,hevc,av1,vp9",
    "--enable-demuxer=vvc,h264,hevc,ivf,obu,mov,mpegts", "--enable-encoder=pcm_s16le,rawvideo",
    "--enable-muxer=vvc,h264,hevc,ivf,obu,mov,mp4,framecrc,rawvideo",
    "--enable-bsf=vvc_mp4toannexb,vvc_metadata,h264_metadata,hevc_metadata,lcevc_metadata,av1_metadata,"
    "vp9_metadata,trace_headers,filter_units,h264_redundant_pps",
    "--enable-filter=scale,format,null", "--enable-protocol=file,pipe",
)


def selection(features):
    packages = [p for p in PACKAGES if p.feature in features]
    entries = {n: patch for n, patch in PATCHES.items() if n in features}
    if entries.keys() != features or {p.feature for p in packages} | ({"nal"} & features) != features:
        raise ValueError("the VVC software cohort has an unregistered provider")
    patches = [PORT / "upstream" / (value + ".patch") for value in entries.values()]
    corrections = list(dict.fromkeys((PORT / p.directory / name).resolve()
                                     for p in packages for name in p.native_patches))
    return packages, entries, patches, corrections


def build(args):
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    archive = args.archive.resolve() if args.archive else None
    if archive:
        stock = out / "src-stock"
        prepare(stock, archive)
    else:
        stock = args.source.resolve()
    core = args.core.resolve()
    compiler = (args.native or core / ".lake/build/bin/nativeC").resolve()
    base = set(args.cohort.read_text().split()) if args.cohort else software_features()
    cohort = base | set(args.extra)
    packages, features, patches, corrections = selection(cohort)
    link = Path(tempfile.mkdtemp(prefix="linked-", dir=out))
    (out / "providers.json").write_text(json.dumps({"features": list(features), "native_fixes":
            [str(path.relative_to(PORT)) for path in corrections]}, indent=2) + "\n")

    def compile_one(mode):
        source, target = out / ("src-" + mode), out / mode
        if archive:
            prepare(source, archive)
        elif not source.exists():
            copytree(stock, source, symlinks=True, ignore=ignore_patterns(".git"))
        target.mkdir(exist_ok=True)
        options = [*FLAGS, "--cc=" + args.cc]
        checked = mode == "checked"
        apply_patches(stock, source, out, features=features if checked else {},
                      patches=[*patches, *corrections] if checked else corrections)
        if checked:
            install(packages, PORT, link, compiler, args.cc, core / "runtime", args.jobs)
            if "nal" in features:
                nal_library(link, compiler, args.cc)
            options += configure_providers(source / "configure", features, packages)
            options += [f"--extra-cflags=-I{link / 'provider-headers'} -I{PORT / 'upstream'}",
                        f"--extra-ldflags=-L{link}"]
        with (out / (mode + ".log")).open("w") as log:
            subprocess.run([source / "configure", *options], cwd=target, stdout=log,
                           stderr=subprocess.STDOUT, check=True)
            subprocess.run(["make", f"-j{args.jobs}", "ffmpeg"], cwd=target, stdout=log,
                           stderr=subprocess.STDOUT, check=True)
        print(f"{mode}: built {target / 'ffmpeg'}", flush=True)

    with ThreadPoolExecutor() as workers:
        list(workers.map(compile_one, ("native", "checked")))
    (out / "last-link.txt").write_text(str(link) + "\n")
    print(f"{len(features)} options and {len(corrections)} matched native fixes")


def built_features(work):
    config = set((work / "checked/config.h").read_text().splitlines())
    cohort = work / "providers.json"
    names = set(PATCHES)
    if cohort.is_file():
        names.update(json.loads(cohort.read_text())["features"])
    return {feature for feature in names
            if f"#define CONFIG_LIBVIVE_{feature.upper().replace('-', '_')} 1" in config}


def registration_policy(work, features, current):
    marker = work / "last-link.txt"
    generation = work / Path(marker.read_text().strip()) if marker.is_file() else None
    policy_file = (generation or work) / "vvc-registrations.json"
    if generation and not current and policy_file.is_file():
        verified = json.loads(policy_file.read_text())
        if {p["feature"] for p in verified["providers"]} == features:
            return verified, policy_file

    # Delivery records describe the checked headers and the expected callers
    # before compiling FFmpeg. Object symbols are observations, never inputs.
    capture = generation / "provider-delivery.json" if generation else None
    installed = json.loads(capture.read_text())["providers"] if capture and capture.is_file() else []
    by_feature = {p["feature"]: p for p in installed}
    if (not current and by_feature.keys() == features - {"nal"} and
            all({"callers", "conditions", "configured"} <= p.keys() for p in installed)):
        providers, basis = list(installed), "installed"
    else:
        packages, _, _, _ = selection(features)
        providers, basis = [], "current"
        for package in packages:
            record = declaration(package)
            compiled = by_feature.get(package.feature, {}).get("co_compiled")
            if compiled:
                record["co_compiled"] = compiled
            providers.append(record)
    if "nal" in features:
        providers.append({"feature": "nal", "callers": {"libavcodec/h2645_parse": NAL_ROOTS},
                          "conditions": [], "configured": []})
    return {"basis": basis, "providers": providers}, policy_file


def registrations(native, checked, features, *, current_declarations=False, jobs=1):
    manifest, policy_file = registration_policy(checked.parent, features, current_declarations)
    owners = defaultdict(set)
    for provider in manifest["providers"]:
        for caller, roots in provider["callers"].items():
            owners[caller].update(roots)
        for caller, _, _ in provider["configured"]:
            owners.setdefault(caller, set())

    # An enabled provider may also declare callers for disabled codecs. Keep
    # candidate-only objects, and require a counterpart for each native caller.
    native_owners = {unit: roots for unit, roots in owners.items() if (native / (unit + ".o")).is_file()}
    checked_owners = {unit: roots for unit, roots in owners.items()
                      if unit in native_owners or (checked / (unit + ".o")).is_file()}
    symbols(native, "stock", callers=native_owners, patches=(), manifest=manifest)
    local = {}
    actual = symbols(checked, "vive", callers=checked_owners, manifest=manifest, local_evidence=local, jobs=jobs)
    for caller, imports in sorted(actual.items()):
        print(f"{caller}: {len(imports)} {' '.join(imports)}")
        if caller in local:
            print(f"  co-compiled: {' '.join(local[caller]['roots'])}")
    print(f"{len(features)} configured providers, {len(actual)} registered objects, "
          f"{sum(map(len, actual.values()))} direct worker imports, "
          f"{sum(len(entry['roots']) for entry in local.values())} co-compiled worker registrations", flush=True)
    receipts = {checked.parent / "imports.json": actual, checked.parent / "co-compiled.json": local,
                policy_file: manifest}
    # Keep the last successful receipts when a different declaration fails.
    for path, data in receipts.items():
        path.write_text(json.dumps(data, indent=2) + "\n")
    return actual


def fate(args, work):
    samples = args.samples.resolve()
    with ThreadPoolExecutor() as workers:
        groups = list(workers.map(lambda mode: run_fate(work / mode, work, samples, args.jobs, "vvc"),
                                  ("native", "checked")))
    if groups[0] != groups[1]:
        raise RuntimeError("the matched native and checked builds configured different VVC FATE targets")
    print(f"{len(groups[0])} VVC FATE targets passed on each build")


def check(args):
    work, stock, samples = args.work.resolve(), args.stock.resolve(), args.samples.resolve()
    native, checked = work / "native", work / "checked"
    link = Path((work / "last-link.txt").read_text().strip())
    registrations(native, checked, built_features(work))
    chain.run(native, checked, samples)
    with tempfile.TemporaryDirectory() as tmp:
        decoded_references(native, samples, Path(tmp), threads=4)
    check_lifecycle.check(stock, checked, samples, 4, error_control=native)
    resampling.run(stock, native, checked, link, samples, args.vvdec, args.vvenc,
                   args.vtm.resolve(), args.cc, workers=(1, 4))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="operation", required=True)
    compile_parser = sub.add_parser("build")
    sources = compile_parser.add_mutually_exclusive_group(required=True)
    sources.add_argument("--archive", type=Path, help="pinned FFmpeg source archive")
    sources.add_argument("--source", type=Path, help="pristine FFmpeg n8.1.1 source directory")
    compile_parser.add_argument("out", type=Path)
    compile_parser.add_argument("--cohort", type=Path, help="rebuild an exact list of provider names, one per line")
    compile_parser.add_argument("--with", dest="extra", nargs="+", default=[], metavar="FEATURE",
                                help="include additional independently qualified providers")
    compile_parser.add_argument("--core", type=Path, default=REPO / "core")
    compile_parser.add_argument("--native", type=Path, help="existing Vive nativeC executable")
    compile_parser.add_argument("--samples", type=Path, help="also qualify both binaries with upstream VVC FATE")
    compile_parser.add_argument("--jobs", type=int, default=os.cpu_count())
    compile_parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    official = sub.add_parser("fate", help="check all configured upstream VVC decoded-frame references")
    official.add_argument("work", type=Path)
    official.add_argument("samples", type=Path)
    official.add_argument("--jobs", type=int, default=os.cpu_count())
    inspect = sub.add_parser("imports", help="verify worker registrations against this build's declarations")
    inspect.add_argument("work", type=Path)
    inspect.add_argument("--current-declarations", action="store_true",
                         help="re-audit the built objects against the current package declarations")
    suite = sub.add_parser("check")
    suite.add_argument("work", type=Path)
    suite.add_argument("samples", type=Path)
    suite.add_argument("--stock", required=True, type=Path, help="uncorrected FFmpeg 8.1.1 build")
    suite.add_argument("--vtm", required=True, type=Path, help="built VTM source tree")
    suite.add_argument("--vvdec", default="vvdecapp")
    suite.add_argument("--vvenc", default="vvencapp")
    suite.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = p.parse_args()
    if args.operation == "build":
        build(args)
        work = args.out.resolve()
        registrations(work / "native", work / "checked", built_features(work), jobs=args.jobs)
        if args.samples:
            fate(args, work)
    elif args.operation == "fate":
        fate(args, args.work.resolve())
    elif args.operation == "imports":
        work = args.work.resolve()
        registrations(work / "native", work / "checked", built_features(work),
                      current_declarations=args.current_declarations)
    else:
        check(args)


if __name__ == "__main__":
    main()
