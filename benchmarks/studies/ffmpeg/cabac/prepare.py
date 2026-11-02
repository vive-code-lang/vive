#!/usr/bin/env python3
"""Build the historical registered H.264 decoders and their observation clients."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
INVENTORY = json.loads((HERE / "sources/inventory.json").read_text())
STUDY = json.loads((HERE / "study.json").read_text())


def unpack_base(repo, base, files, dest):
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as scratch:
        archive = Path(scratch) / "source.tar"
        subprocess.run(["git", "-C", repo, "archive", "--output", archive, base,
                        "LICENSE", "NOTICE", *files], check=True)
        subprocess.run(["tar", "-xf", archive, "-C", dest], check=True)


def apply_patch(dest, name):
    patch = HERE / "sources" / (name + ".patch")
    subprocess.run(["git", "apply", "--whitespace=nowarn", patch], cwd=dest, check=True,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(dest.parent)})


def stage(repo, sources):
    compiler = INVENTORY["compiler"]
    for name, pin in {"issuer": compiler["revision"], "issuer-packed": INVENTORY["packed_compiler"],
                      "skip": INVENTORY["providers"]["skip"],
                      **INVENTORY["providers"]}.items():
        dest = sources / name
        if (dest / "revision").is_file() and (dest / "revision").read_text().strip() == pin:
            continue
        sources.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=sources) as scratch:
            tree = Path(scratch) / "source"
            if name == "issuer":
                unpack_base(repo, compiler["base"], compiler["base_files"], tree)
                apply_patch(tree, "compiler")
            elif name == "issuer-packed":
                shutil.copytree(sources / "issuer", tree, ignore=shutil.ignore_patterns(".lake"))
                apply_patch(tree, "compiler-packed")
            elif name == "skip":
                unpack_base(repo, INVENTORY["public_base"], INVENTORY["port_files"], tree)
                apply_patch(tree, name)
            else:
                shutil.copytree(sources / "skip", tree)
                apply_patch(tree, name)
            (tree / "revision").write_text(pin + "\n")
            tree.rename(dest)


def recipe(build):
    output = subprocess.check_output(["make", "-snW", "libavcodec/libavcodec.a",
                                      "V=1", "ffmpeg_g"], cwd=build, text=True)
    line, = [line for line in output.splitlines() if " -o ffmpeg_g " in line]
    return shlex.split(line)


def observer_source(header):
    # Wrap the original public ABI. Every wrapper forwards every argument once.
    exports = re.findall(r"bool (vive_\w+)\s*\(([^;]+?)\);", header.read_text(), re.S)
    text = ['#include "h264_cabac_vive.h"', '#include <inttypes.h>', '#include <stdio.h>',
            '#include <stdlib.h>', f'static uint64_t calls[{len(exports)}], syntax[16], skips[3];']
    for i, (name, args) in enumerate(exports):
        params = [arg.strip() for arg in args.split(",")]
        decl = ", ".join(f"{arg} p{j}" for j, arg in enumerate(params))
        passed = ", ".join(f"p{j}" for j in range(len(params)))
        text += [f"extern bool __real_{name}({args});", f"bool __wrap_{name}({decl}) {{",
                 f"  ++calls[{i}];", f"  bool ok = __real_{name}({passed});"]
        if name == "vive_h264_cabac_syntax":
            text += ["  if (p8 >= 16) abort();", "  ++syntax[p8];"]
        if name == "vive_h264_cabac_skip_end":
            text += ["  if (ok) {", "    uint64_t outcome = *p11 >> 45;",
                     "    if (outcome >= 3) abort();", "    ++skips[outcome];", "  }"]
        text += ["  return ok;", "}"]
    text += ['__attribute__((destructor)) static void report(void) {']
    for i, (name, _) in enumerate(exports):
        text += [f'  fprintf(stderr, "CABAC_PROVIDER {name} %" PRIu64 "\\n", calls[{i}]);']
    text += ['  for (int i = 0; i < 16; ++i)',
             '    fprintf(stderr, "CABAC_SYNTAX %d %" PRIu64 "\\n", i, syntax[i]);',
             '  for (int i = 0; i < 3; ++i)',
             '    fprintf(stderr, "CABAC_SKIP %d %" PRIu64 "\\n", i, skips[i]);', '}']
    return "\n".join(text) + "\n", ["-Wl,--wrap=" + name for name, _ in exports]


def clients(name, source, out, cc, build=None, provider=None, cabac_object=None):
    build = build or out / ("stock" if name == "stock" else "vive")
    link = recipe(build)
    port = source / "ports/ffmpeg/h264_cabac"
    programs = {"ffmpeg": str(build / "ffmpeg")}
    if provider:
        link[link.index("-lvive_h264_cabac")] = str(provider)
    if cabac_object:
        link.insert(link.index("-lavcodec"), str(cabac_object))
    if provider or cabac_object:
        exe = out / "ffmpeg"
        cmd = link.copy()
        cmd[cmd.index("ffmpeg_g")] = str(exe)
        subprocess.run(cmd, cwd=build, check=True)
        programs["ffmpeg"] = str(exe)
    variants = [("", [])]
    if name != "stock":
        source_text, wraps = observer_source(port / "h264_cabac_vive.h")
        (out / "observer.c").write_text(source_text)
        obj = out / "observer.o"
        subprocess.run([cc, "-std=c11", "-O2", "-I", port, "-c", out / "observer.c", "-o", obj], check=True)
        variants.append(("-observed", [str(obj), *wraps]))
        cmd = link.copy()
        observed = out / "ffmpeg-observed"
        cmd[cmd.index("ffmpeg_g")] = str(observed)
        cmd[cmd.index("-lavcodec"):cmd.index("-lavcodec")] = [str(obj)]
        subprocess.run([*cmd, *wraps], cwd=build, check=True)
        programs["ffmpeg-observed"] = str(observed)
    if name in STUDY["studies"]["packed"]["arms"]:
        obj = out / "preloaded.o"
        subprocess.run([cc, "-std=c11", "-O3", "-I", build, "-I", build / "src", "-c",
                        source / "ports/ffmpeg/h264_idct_bench.c", "-o", obj], check=True)
        for suffix, extra in variants:
            cmd = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
            exe = out / ("preloaded" + suffix)
            i = cmd.index("ffmpeg_g")
            cmd[i:i + 1] = [str(exe), str(obj), *extra]
            subprocess.run(cmd, cwd=build, check=True)
            programs[exe.name] = str(exe)
    imports = sorted(set(re.findall(r"\bU (vive_\w+)",
                                    subprocess.check_output(["nm", "-u", cabac_object or build / "libavcodec/h264_cabac.o"],
                                                            text=True))))
    if bool(imports) != (name != "stock"):
        raise ValueError(f"{name} has unexpected checked CABAC imports: {imports}")
    return programs, imports


def build_arm(name, args, sources, native, core, compiler, jobs):
    out = args.cache / "products" / name
    out.mkdir(parents=True, exist_ok=True)
    source = sources / ("skip" if name == "stock" else name)
    receipt = out / "registered.json"
    cc = subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]
    if receipt.exists():
        saved = json.loads(receipt.read_text())
        if saved["compiler"] == compiler and saved["cc"] == cc:
            return saved
    start = time.monotonic()
    if not args.link_only:
        command = [sys.executable, "-S", source / "ports/ffmpeg/h264_cabac/build.py",
                   "--out", out, "--archive", args.archive, "--mode", "stock" if name == "stock" else "vive",
                   "--native-c", native, "--runtime", core / "runtime", "--cc", args.cc, "-j", str(jobs)]
        with (out / "build.log").open("w") as log:
            subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True)
    programs, imports = clients(name, source, out, args.cc)
    row = {"provider": INVENTORY["providers"].get(name), "compiler": compiler,
           "ffmpeg": INVENTORY["ffmpeg"], "cc": cc,
           "programs": programs, "cabac_object_imports": imports, "prepare_s": time.monotonic() - start}
    receipt.write_text(json.dumps(row, indent=2) + "\n")
    return row


def syntax_controls(cache, sources, cc, workers):
    build = cache / "products/quad/vive"
    stock_source = (build / "src").resolve() / "libavcodec"
    original = (stock_source / "h264_cabac.c").read_text().splitlines(keepends=True)
    listing = subprocess.check_output(["make", "-snW", "libavcodec/h264_cabac.c", "V=1",
                                       "libavcodec/h264_cabac.o"], cwd=build, text=True)
    compile_line, = [shlex.split(line) for line in listing.splitlines()
                     if " -c " in line and line.endswith("h264_cabac.c")]
    parent = json.loads((cache / "products/quad/registered.json").read_text())

    def build_family(item):
        family, switches = item
        arm = "native-" + family
        out = cache / "products" / arm
        out.mkdir(parents=True, exist_ok=True)
        receipt = out / "registered.json"
        if receipt.exists() and json.loads(receipt.read_text())["cc"] == parent["cc"]:
            return
        start = time.monotonic()
        source = original.copy()
        for switch in switches:
            i = switch["line"] - 1
            if source[i].strip() != "#if CONFIG_LIBVIVE_H264_CABAC":
                raise ValueError(f"{family} no longer selects the pinned FFmpeg registration at line {i + 1}")
            source[i] = "#if 0\n"
        cfile, obj = out / "h264_cabac.c", out / "h264_cabac.o"
        cfile.write_text("".join(source))
        command = compile_line.copy()
        command[command.index("-o") + 1] = str(obj)
        if "-MF" in command:
            command[command.index("-MF") + 1] = str(out / "h264_cabac.d")
        command[-1:] = ["-I", str(stock_source), str(cfile)]
        subprocess.run(command, cwd=build, check=True)
        programs, imports = clients(arm, sources / "quad", out, cc, build=build, cabac_object=obj)
        receipt.write_text(json.dumps({**parent, "native_syntax_family": family, "programs": programs,
                                       "cabac_object_imports": imports, "prepare_s": time.monotonic() - start},
                                      indent=2) + "\n")

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(build_family, STUDY["syntax_families"].items()))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=REPO)
    p.add_argument("--cache", type=Path, default=Path("/tmp/vive-ffmpeg-cabac"))
    p.add_argument("--archive", type=Path, default=REPO / ".research-cache/ffmpeg/n8.1.1.tar.gz")
    p.add_argument("--sources", type=Path, help="already staged issuer and historical provider trees")
    p.add_argument("--native-c", type=Path, help="prebuilt nativeC for the pinned compiler")
    p.add_argument("--packed-native-c", type=Path, help="prebuilt nativeC for the earlier packed-state study")
    p.add_argument("--cc", default="clang")
    p.add_argument("--lake", default="lake", help="Lake from Lean 4.19.0")
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--parallel-products", type=int, default=2)
    historical = [name for name in STUDY["studies"] if name != "unification"]
    p.add_argument("--study", choices=historical, nargs="+", default=historical)
    p.add_argument("--stage-only", action="store_true")
    p.add_argument("--link-only", action="store_true", help="attach clients to an existing complete product build")
    a = p.parse_args()
    a.cache = a.cache.resolve()
    a.archive = a.archive.resolve()
    sources = a.sources.resolve() if a.sources else a.cache / "sources"
    if not a.sources:
        stage(a.repo.resolve(), sources)
    if a.stage_only:
        return
    requested = {arm for name in a.study for arm in STUDY["studies"][name]["arms"]}
    arms = [arm for arm in ("stock", *INVENTORY["providers"]) if arm in requested]
    early = {"unpacked", "packed"}
    compilers = {}
    for name, revision, tool in [("issuer", INVENTORY["compiler"]["revision"], a.native_c),
                                 ("issuer-packed", INVENTORY["packed_compiler"], a.packed_native_c)]:
        core = sources / name / "core"
        native = tool.resolve() if tool else core / ".lake/build/bin/nativeC"
        needed = bool(early & requested) if name == "issuer-packed" else bool(set(arms) - early - {"stock"})
        if needed and not native.exists() and not a.link_only:
            subprocess.run([a.lake, "build", "nativeC"], cwd=core, check=True)
        compilers[name] = (native, core, revision)
    workers = min(a.jobs, a.parallel_products)
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futures = []
        for name in arms:
            native, core, pin = compilers["issuer-packed" if name in early else "issuer"]
            futures.append(pool.submit(build_arm, name, a, sources, native, core,
                                       None if name == "stock" else pin, max(1, a.jobs // workers)))
        for future in futures:
            future.result()
    if "syntax" in a.study:
        syntax_controls(a.cache, sources, a.cc, workers)
    print(f"Prepared {len(requested)} registered products in {a.cache}")


if __name__ == "__main__":
    main()
