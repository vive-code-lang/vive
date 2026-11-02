#!/usr/bin/env python3
"""Prepare pinned FFmpeg registration objects, checked providers and resident clients."""
import argparse
import concurrent.futures
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from sources import INVENTORY, ISSUERS, compiler_source, stage_ports

REPO = HERE.parents[3]
STUDY = json.loads((HERE / "study.json").read_text())
STOCK = INVENTORY["ffmpeg"]
PROVIDERS = INVENTORY["providers"]


def run(command, **kwargs):
    return subprocess.run(command, check=True, **kwargs)


def core_tools(a, names):
    tools = {}
    for name in names:
        if a.tools:
            core = a.tools / name / "core"
        else:
            core = compiler_source(a.repo, a.sources, name)
            if not (core / ".lake/build/bin/nativeC").exists():
                run([a.lake, "build", "nativeC"], cwd=core)
        tools[name] = core / ".lake/build/bin/nativeC"
        if not tools[name].is_file():
            raise FileNotFoundError(f"Missing {name} compiler at {tools[name]}")
    return tools


def provider_view(work, name, source, native, imports):
    shared_source = name in {"before", "after"}
    view = work / ("shared-inputs" if shared_source else "registered-sources") / name
    if not view.exists():
        (view / "core").mkdir(parents=True)
        shutil.copytree(source / "ports", view / "ports")
        if shared_source:
            shutil.copytree(imports, view / "core/std")
            for unit in view.rglob("*.vive"):
                lines = unit.read_text().splitlines(keepends=True)
                unit.write_text("".join(line for line in lines if line.strip() != "import storage"))
            for relative in ("flac_encode.vive", "flac_profile.vive", "flac_lpc.vive", "pcm/linear.vive"):
                entry = view / "ports/ffmpeg" / relative
                body = entry.with_name("body-" + entry.name)
                entry.rename(body)
                directive = "import storage\n" if name == "before" else ""
                entry.write_text(directive + "import " + body.name + "\n")
        else:
            (view / "core/std").symlink_to(imports)
        (view / "core/runtime").symlink_to(native.parents[3] / "runtime")
    return view


def upstream_build(a, name, tools):
    out = a.products / name
    mode = "stock" if name == "stock" else "vive"
    build = out / mode
    if (build / "ffmpeg").exists() and (build / "ffprobe").exists():
        return build
    source = a.sources / ("paired" if name == "stock" else name)
    cmd = [sys.executable, "-I", source / "ports/ffmpeg/upstream/flac_encode_build.py",
           "--out", out, "--archive", a.archive, "--mode", mode, "--cc", a.cc, "-j", str(a.jobs)]
    if mode == "vive":
        native = tools["integer"]
        cmd += ["--native-c", native, "--vive-root", provider_view(a.work, name, source, native, a.sources / "order/core/std")]
        if name != "order":
            cmd += ["--ieee-native", tools["ieee"]]
    out.mkdir(parents=True, exist_ok=True)
    with (out / "build.log").open("w") as log:
        run(cmd, stdout=log, stderr=subprocess.STDOUT)
    return build


def load_linker(source):
    spec = importlib.util.spec_from_file_location("flac_resident_linker", source / "avclient.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.client_link


def native_client(build, cc, link_line, source, target, include, extra=(), objects=(), wrap=(), library=None):
    root = (build / "src").resolve()
    obj = target.with_suffix(".o")
    internal = ["-fPIC", "-DPIC", "-DHAVE_AV_CONFIG_H"] if source.name == "flac_lpc_stage_bench.c" else []
    run([cc, "-std=c11", "-O3", "-D_POSIX_C_SOURCE=200809L", *internal,
         "-I", build, "-I", root, "-I", root / "libavcodec", "-I", include,
         *extra, "-c", source, "-o", obj])
    command = list(link_line)
    index = command.index("ffprobe_g")
    command[index:index+1] = [str(target), str(obj), *map(str, objects), *["-Wl,--wrap="+n for n in wrap]]
    if library:
        command[command.index("-lvive_flac_encode")] = str(library)
    run(command, cwd=build)


def make_clients(a, name, build, source, library=None):
    dest = a.products / name
    dest.mkdir(parents=True, exist_ok=True)
    if (dest / "receipt.json").exists():
        return
    start = time.monotonic()
    upstream = source / "ports/ffmpeg/upstream"
    api = upstream / "flac_encode_api.c"
    include = (library.parent if library else dest / "link") / "include"
    link = load_linker(upstream)(build)
    arm = 0 if name == "stock" else 1 if name == "order" else 2
    native_client(build, a.cc, link, api, dest / "registered", include, library=library)
    native_client(build, a.cc, link, upstream / "flac_lpc_stage_bench.c", dest / "lpc",
                  include, extra=[f"-DFLAC_LPC_ARM={arm}"], library=library)
    if name == "stock":
        root = (build / "src").resolve()
        flac = (root / "libavcodec/flacenc.c").read_text()
        pos = flac.index("    opt_order = ff_lpc_calc_coefs(&s->lpc_ctx, smp, n, min_order, max_order,")
        capture = dest / "capture-flacenc.c"
        capture.write_text("#include <stdio.h>\n#include <stdlib.h>\n"+flac[:pos]+
                           (HERE / "capture.inc").read_text()+flac[pos:])
        capture_obj = dest / "capture-flacenc.o"
        run([a.cc, "-std=c11", "-O3", "-fPIC", "-DPIC", "-DHAVE_AV_CONFIG_H", "-I", build,
             "-I", root, "-I", root / "libavcodec", "-c", capture, "-o", capture_obj])
        native_client(build, a.cc, link, api, dest / "capture", include, objects=[capture_obj])
    else:
        paired = name in {"paired", "before", "after"}
        symbols = ["vive_flac_profile_order"]
        if arm == 2:
            symbols += ["vive_flac_lpc_window", "vive_flac_lpc_autocorr"]
        if paired:
            symbols.append("vive_flac_lpc_window_avx2")
        obj = dest / "observe-providers.o"
        run([a.cc, "-std=c11", "-O2", f"-DOBSERVE_LPC={int(arm==2)}", f"-DOBSERVE_AVX2={int(paired)}",
             "-c", HERE / "observe.c", "-o", obj])
        native_client(build, a.cc, link, api, dest / "observed", include, objects=[obj],
                      wrap=symbols, library=library)
    checked = name != "stock"
    public = name in {"before","after"}
    revision = PROVIDERS["paired" if public else name] if checked else STOCK
    record = {
        "provider":name, "ffmpeg":STOCK, "provider_source":revision, "receiver":STUDY["receiver"],
        "integer_core":ISSUERS[name if public else "integer"] if checked else None,
        "ieee_core":ISSUERS[name if public else "ieee"] if arm==2 else None,
        "integer_imports":PROVIDERS["order"] if checked else None,
        "source_form":"shared procedure graph with issuer-specific import wrapper" if public else "historical source",
        "stage_arm":arm, "shared_registration": "paired" if public else name,
        "cc":subprocess.check_output([a.cc,"--version"],text=True).splitlines()[0],
        "checked_flags": {
            **({"integer": "-std=c11 -O3 -fPIC"} if checked else {}),
            **({"ieee": "-fno-fast-math -frounding-math -ffp-contract=off"} if arm == 2 else {}),
            **({"welch_avx2": "-mavx2 -mfma"} if name in {"paired", "before", "after"} else {}),
        },
        "clients_seconds":round(time.monotonic()-start,3),
    }
    (dest / "receipt.json").write_text(json.dumps(record,indent=2)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--work", type=Path, default=REPO / ".research-cache/benchmarks/flac-resident")
    parser.add_argument("--sources", type=Path, help="recovered provider and compiler source cache")
    parser.add_argument("--products", type=Path, help="registered product cache")
    parser.add_argument("--tools", type=Path, help="prepared integer/ieee/before/after Core trees with matching runtimes")
    parser.add_argument("--archive", type=Path, default=REPO / ".research-cache/ffmpeg/n8.1.1.tar.gz")
    parser.add_argument("--study", choices=[*STUDY["studies"], "all"], default="all")
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=8, help="FFmpeg build jobs per product")
    parser.add_argument("--parallel", type=int, default=2, help="concurrent FFmpeg builds")
    args = parser.parse_args()
    args.repo = args.repo.resolve()
    args.work = args.work.resolve()
    args.archive = args.archive.resolve()
    args.sources = (args.sources or args.work / "sources").resolve()
    args.products = (args.products or args.work / "products").resolve()
    if args.tools:
        args.tools = args.tools.resolve()
    args.work.mkdir(parents=True, exist_ok=True)
    with (args.work / "prepare.lock").open("a") as preparation_lock:
        fcntl.flock(preparation_lock, fcntl.LOCK_EX)
        prepare(args)


def prepare(args):
    stage_ports(args.repo, args.sources)
    studies = list(STUDY["studies"].values()) if args.study == "all" else [STUDY["studies"][args.study]]
    providers = list(dict.fromkeys(name for study in studies for name in study["arms"]))
    matched = [name for name in providers if name in {"before", "after"}]
    registered = [name for name in providers if name not in matched]
    if matched and "paired" not in registered:
        registered.append("paired")
    issuers = ["integer", "ieee", *matched]
    if args.sources_only:
        for name in issuers:
            compiler_source(args.repo, args.sources, name)
        print(args.sources)
        return
    if all((args.products / name / "receipt.json").is_file() for name in providers):
        print(json.dumps({"products": str(args.products), "providers": providers, "cached": True}))
        return
    if platform.system() != "Linux" or platform.machine() not in {"x86_64", "amd64"}:
        raise SystemExit("The historical registered IEEE and AVX2 provider needs Linux x86-64.")
    tools = core_tools(args, issuers)
    start = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.parallel) as pool:
        builds = dict(zip(registered, pool.map(lambda name: upstream_build(args, name, tools), registered)))
    receiver = args.sources / "paired"
    for name in registered:
        make_clients(args, name, builds[name], receiver)
    if matched:
        upstream = receiver / "ports/ffmpeg/upstream"
        sys.path.insert(0, str(upstream))
        generate = runpy.run_path(str(upstream / "flac_encode_build.py"))["library"]
        for name in matched:
            dest = args.products / name
            if (dest / "receipt.json").exists():
                continue
            link = dest / "link"
            native = tools[name]
            view = provider_view(args.work, name, receiver, native, args.sources / "order/core/std")
            generate(link, native, args.cc, view, None, native)
            make_clients(args, name, builds["paired"], receiver, link / "libvive_flac_encode.a")
    print(json.dumps({"products": str(args.products), "providers": providers,
                      "build_seconds": round(time.monotonic() - start, 3)}))


if __name__ == "__main__":
    main()
