"""Build the registered H.264 predictor clients from their Core and FFmpeg sources."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import urllib.request
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(ROOT), str(HERE.parent), str(ROOT / "ports/ffmpeg")]
from benchmarks.build import lake_for
from benchmarks.studies.core.compiler_trials.prepare import fetch_revision
from benchmarks.studies.ffmpeg.reservation_products.sdk import command, compile_unit, link_tool, registered_units
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core
from h264_idct_bench import client

STUDY = json.loads((HERE / "study.json").read_text())
FLAGS = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
         "--disable-ffplay", "--disable-ffprobe", "--enable-ffmpeg", "--enable-protocol=file,pipe",
         "--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264", "--enable-muxer=rawvideo",
         "--enable-encoder=rawvideo", "--enable-filter=scale,format,null"]
DEFAULT_CACHE = ROOT / ".research-cache/benchmarks/h264-intra"


def sources(repo, cache, count):
    record = STUDY["stages"][str(count)]
    target = cache / "sources" / str(count)
    with issuer_lock(target):
        if not target.is_dir():
            fetch_revision(repo, record["source"])
            with TemporaryDirectory(dir=target.parent) as temp:
                staged = Path(temp) / "source"
                staged.mkdir()
                archive(repo, record["source"], [*STUDY["source_files"], "ports/ffmpeg/h264_idct_bench.c",
                        "LICENSE", "NOTICE", "ports/ffmpeg/upstream/licenses"], staged)
                if "patch" in record:
                    subprocess.run(["git", "apply", HERE / record["patch"]], cwd=staged, check=True)
                staged.rename(target)
    return target


def runtime_headers(repo, cache, system=sys.platform):
    revision = STUDY["linux_runtime"] if system.startswith("linux") else STUDY["compiler"]
    target = cache / "sources" / ("runtime-" + revision[:8])
    with issuer_lock(target):
        if not target.is_dir():
            fetch_revision(repo, revision)
            with TemporaryDirectory(dir=target.parent) as temp:
                staged = Path(temp) / "source"
                staged.mkdir()
                archive(repo, revision, ["core/runtime", "LICENSE", "NOTICE"], staged)
                staged.rename(target)
    return target / "core/runtime"


def compiler(args, role):
    if role in args.issuers:
        return args.issuers[role]
    revision = STUDY["compiler" if role == "historical" else role]
    target = args.cache / "compiler/issuers" / revision
    if not (target / "revision").is_file():
        fetch_revision(args.repo, revision)
    core = prepare_core(args.repo, args.cache / "compiler", revision)
    exe = core / ".lake/build/bin/nativeC"
    with issuer_lock(exe):
        if not exe.is_file():
            lake = lake_for(core, args.lake)
            env = os.environ | {"PATH": str(Path(lake).resolve().parent) + os.pathsep + os.environ["PATH"]}
            command([lake, "build", "nativeC"], core, args.cache / ("compiler-" + role + ".log"), env)
    return exe


def sdk(args):
    if args.stock_sdk:
        return args.stock_sdk, (args.stock_sdk / "src").resolve()
    bundle = args.archive or args.cache / "n8.1.1.tar.gz"
    if not bundle.is_file():
        with issuer_lock(bundle):
            if not bundle.is_file():
                partial = bundle.with_suffix(".partial")
                urllib.request.urlretrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + STUDY["upstream"], partial)
                partial.replace(bundle)
    folder = args.cache / "sdk"
    source, build = folder / "source", folder / "stock"
    with issuer_lock(folder):
        folder.mkdir(exist_ok=True)
        if not source.is_dir():
            with TemporaryDirectory(dir=folder) as temp:
                subprocess.run(["tar", "-xf", bundle, "-C", temp], check=True)
                extracted, = Path(temp).iterdir()
                extracted.rename(source)
        build.mkdir(exist_ok=True)
        if not (build / "config.h").is_file():
            command([source / "configure", *FLAGS, "--cc=" + args.cc], build, folder / "configure.log")
        if not (build / "ffmpeg").is_file():
            command(["make", "-j" + str(args.jobs), "ffmpeg"], build, folder / "build.log")
    return build, source


def libraries(stage, folder, names, native, runtime, cc, unified):
    port = stage / "ports/ffmpeg"
    source = port / "h264_pred.vive"
    if unified:
        normalized = folder / "h264_pred.vive"
        normalized.write_text(source.read_text().replace("import storage\n", ""))
        source = normalized
    objects, trace = [], []
    for name in names:
        stem = "h264_pred" if len(names) == 1 else name
        unit, obj, traced = (folder / (stem + ext) for ext in (".c", ".o", "-trace.o"))
        with unit.open("wb") as output:
            subprocess.run([native, "export", source, name, "vive_" + name], cwd=native.resolve().parents[3],
                           stdout=output, check=True)
        flags = [cc, "-std=c11", "-O3", "-fPIC", "-I", runtime]
        command([*flags, "-c", unit, "-o", obj], folder, folder / "build.log")
        command([*flags, "-Dvive_" + name + "=vive_traced_" + name, "-c", unit, "-o", traced],
                folder, folder / "build.log")
        objects.append(obj)
        trace.append(traced)
    capture = folder / "capture.o"
    command([cc, "-O3", "-std=c11", "-I", port / "upstream", "-c", port / "upstream/h264_pred_capture.c",
             "-o", capture], folder, folder / "build.log")
    release, traced = folder / "libvive_h264_pred.a", folder / "libvive_h264_trace.a"
    command(["ar", "rcs", release, *objects], folder, folder / "build.log")
    command(["ar", "rcs", traced, capture, *trace], folder, folder / "build.log")
    return release, traced


def portable_component(build, upstream, out, checked, headers):
    name = "libavcodec/h264pred"
    overlay = out / "source"
    source = overlay / (name + ".c")
    source.parent.mkdir(parents=True, exist_ok=True)
    text = (checked / "source" / (name + ".c")).read_text()
    text = text.replace('#include "h264_pred_adapter.h"',
                        '#include "h264_pred_adapter.h"\n#include "portable_slots.h"')
    arch = text.index("#if ARCH_AARCH64", text.index("void ff_h264_pred_init("))
    checked_init = text.index("#if CONFIG_LIBVIVE_H264_PRED", arch)
    end = text.index("#endif", checked_init)
    source.write_text(text[:arch] + "    const H264PredContext portable = *h;\n" +
                      text[arch:checked_init] + "    const H264PredContext stock = *h;\n" +
                      text[checked_init:end] + "    use_portable_slots(h, &stock, &portable);\n" + text[end:])
    obj = out / "components" / (name + ".o")
    flags = ["-DCONFIG_LIBVIVE_H264_PRED=1", "-I" + str(headers), "-I" + str(HERE)]
    compile_unit(build, upstream, overlay, name, obj, flags, out / "build.log")
    return obj


def product(args, build, upstream, count, role):
    label = "stock" if role == "stock" else f"{count}-{role}"
    out = args.cache / "products" / label
    with issuer_lock(out):
        if (out / "build.json").is_file():
            return out
        out.mkdir(parents=True, exist_ok=True)
        stage = sources(args.repo, args.cache, count)
        original = stage / "ports/ffmpeg"
        objects = []
        issued = {}
        if role == "stock":
            shutil.copy2(build / "ffmpeg", out / "ffmpeg")
        elif role == "portable":
            selected = product(args, build, upstream, count, "after")
            component = portable_component(build, upstream, out, selected, original / "upstream")
            release = selected / "libvive_h264_pred.a"
            objects = [component, release]
            link_tool(build, "ffmpeg", out / "ffmpeg", [component], [release], out / "build.log")
        else:
            tool = compiler(args, role)
            runtime = runtime_headers(args.repo, args.cache) if role == "historical" else tool.resolve().parents[3] / "runtime"
            names = STUDY["stages"][str(count)]["exports"]
            release, trace = libraries(stage, out, names, tool, runtime, args.cc, role == "after")
            components = registered_units(build, upstream, out, ["libavcodec/h264pred"],
                                          [original / "upstream/h264_pred.patch"],
                                          ["-DCONFIG_LIBVIVE_H264_PRED=1", "-I" + str(original / "upstream")])
            objects = [*components, release]
            link_tool(build, "ffmpeg", out / "ffmpeg", components, [release], out / "build.log")
            link_tool(build, "ffmpeg", out / "trace-ffmpeg", components, [trace], out / "build.log")
            issued = {p.name:p.stat().st_size for p in out.glob("*.c")}
        client(build, out / "resident", args.cc, source=original / "h264_idct_bench.c", link_objects=objects)
        record = STUDY["stages"][str(count)]
        receipt = {"role": role, "callbacks": 0 if role == "stock" else count, "source": record["source"],
                   "source_patch": record.get("patch"), "compiler_revision": (
                       STUDY["compiler" if role == "historical" else role] if role not in ("stock","portable") else None),
                   "external_stock_sdk": str(args.stock_sdk) if args.stock_sdk else None,
                   "upstream": STUDY["upstream"], "issued_c_bytes": issued, "native_bytes": (out / "resident").stat().st_size,
                   "external_compiler": str(args.issuers[role]) if role in args.issuers else None}
        (out / "build.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return out


def products(args, count):
    stage = STUDY["stages"][str(count)]
    build, upstream = sdk(args)
    if args.comparison == "specialize":
        from benchmarks.studies.ffmpeg.h264_intra.specialize import build_pair
        selected = product(args, build, upstream, count, "after")
        source = sources(args.repo, args.cache, count) / "ports/ffmpeg"
        core = compiler(args, "after").resolve().parents[3]
        variants = build_pair(build, upstream, selected, source, core, stage["exports"], args.cc,
                              args.cache / "products" / (str(count) + "-specialization"), args.llvm_link)
        return {"stock": product(args, build, upstream, count, "stock"), **variants}
    roles = {"stock": (count, "stock")}
    if args.comparison == "original":
        roles["vive"] = count, "historical"
        if stage["previous"]:
            roles["previous"] = stage["previous"], "historical"
    elif args.comparison == "unification":
        roles.update(before=(count, "before"), after=(count, "after"))
    else:
        roles.update(portable=(count, "portable"), after=(count, "after"))
    prepared = {name: product(args, build, upstream, n, role) for name, (n, role) in roles.items()}
    if args.comparison in ("portable", "instructions"):
        for arm, folder in prepared.items():
            probe = folder / "dispatch"
            with issuer_lock(probe):
                if not probe.is_file():
                    linked = [] if arm == "stock" else [folder / "components/libavcodec/h264pred.o",
                                                       prepared["after"] / "libvive_h264_pred.a"]
                    client(build, probe, args.cc, source=HERE / "dispatch.c", link_objects=linked)
    return prepared


def options(parser):
    parser.add_argument("stage", type=int, choices=[int(k) for k in STUDY["stages"]])
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=DEFAULT_CACHE)
    parser.add_argument("--archive", type=Path, help="pinned FFmpeg n8.1.1 source archive")
    parser.add_argument("--stock-sdk", type=Path, help="matching configured FFmpeg H.264 SDK with its source link")
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=PATH", help="prepared historical/before/after nativeC")
    parser.add_argument("--comparison", choices=("original", "unification", "portable", "instructions", "specialize"),
                        default="original")
    parser.add_argument("--llvm-link", help="LLVM linker matching Clang for the specialization comparison")
    parser.add_argument("--lake")
    parser.add_argument("--cc", default=os.environ.get("CC", shutil.which("clang") or "clang"))
    parser.add_argument("--jobs", "-j", type=int, default=4)


def normalize(args):
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    args.issuers = {k: Path(v).resolve() for k, v in (item.split("=", 1) for item in args.issuer)}
    if args.stock_sdk:
        args.stock_sdk = args.stock_sdk.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    normalize(args)
    if args.stage_only:
        stage = STUDY["stages"][str(args.stage)]
        numbers = [args.stage, *([stage["previous"]] if stage["previous"] else [])]
        print(json.dumps({"sources": {n:str(sources(args.repo, args.cache, n)) for n in numbers},
                          "runtime":{system:str(runtime_headers(args.repo, args.cache, system)) for system in ("linux", "darwin")}}))
    else:
        print(json.dumps({arm: str(p) for arm, p in products(args, args.stage).items()}))


if __name__ == "__main__":
    main()
