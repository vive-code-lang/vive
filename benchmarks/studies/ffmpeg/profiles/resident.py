"""Sample source-matched registered VP8 and WebP decoders on preloaded original media."""
import argparse
from bisect import bisect_right
from collections import Counter
import gzip
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from urllib.request import urlretrieve

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ORIGINAL = HERE / "original"
EARLY = "adfb9336060432dc49876fc10644f0f6353885e6"
LATE = "c76fe1936fa62cfc2afb73cec57b3ce470f4cc57"
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
FAMILIES = json.loads((ORIGINAL / "plans.json").read_text())


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def run(argv, **kwargs):
    return subprocess.check_output(argv, **kwargs)


def issuer(args, early):
    given = args.motion_core if early else args.residual_core
    if given:
        return given.resolve()
    late = args.cache / "sources/h264-external-compiler/core"
    if not late.is_dir():
        subprocess.run([sys.executable, HERE.parent / "packet_products/build.py", "stage",
                        "h264-external-compiler", "--repo", args.repo, "--sources", args.cache / "sources"], check=True)
    core = late
    if early:
        core = args.cache / "motion-issuer/core"
        if not core.is_dir():
            shutil.copytree(late, core, ignore=shutil.ignore_patterns(".lake"))
            run(["git", "apply", "--whitespace=nowarn", "-"], cwd=core.parent,
                input=gzip.decompress((ORIGINAL / "motion-core.patch.gz").read_bytes()),
                env={**os.environ, "GIT_CEILING_DIRECTORIES": str(args.cache)})
            (core.parent / "revision").write_text(EARLY + "\n")
    if not (core / ".lake/build/bin/nativeC").is_file():
        subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    return core


def source_tree(args):
    if args.vp8_source:
        return args.vp8_source.resolve()
    return module("ffmpeg_sources", HERE.parent / "prepare.py").stage(args.repo, args.cache / "sources", "vp8")


def named_functions(core, lean, roots):
    """Use the original checked loader and lowerKeys index for local vv_p_N symbols."""
    names = {}
    env = {**os.environ, "VIVE_STDLIB": str(core / "std"), "LEAN_PATH": str(core / ".lake/build/lib/lean")}
    for entry, src in roots:
        result = run([lean, "--run", ORIGINAL / "vp8/experiments/motion_names.lean", src, entry],
                     cwd=core, env=env, text=True)
        mapping = {}
        for line in result.splitlines():
            index, alias, location = line.split(maxsplit=2)
            path, lineno = location.rsplit(":", 1)
            decl = Path(path).read_text().splitlines()[int(lineno) - 1]
            original = re.search(r"\b(?:proc|table) (\w+)", decl)
            mapping["vv_p_" + index] = original.group(1) if original else alias
        names[entry + ".c"] = mapping
    return names


def spans(exe, names):
    result, unit = [], ""
    for line in run(["readelf", "-sW", exe], text=True).splitlines():
        match = re.match(r"\s*\d+:\s+([\da-f]+)\s+(\d+)\s+(\w+)\s+(\w+)\s+\w+\s+(\w+)\s+(\S+)", line)
        if not match:
            continue
        address, size, kind, scope, section, symbol = match.groups()
        if kind == "FILE":
            unit = symbol
        if kind == "FUNC" and section not in ("UND", "ABS") and int(size):
            begin = int(address, 16)
            origin = unit if scope == "LOCAL" else ""
            result.append((begin, begin + int(size), names.get(origin, {}).get(symbol, symbol), origin, symbol))
    return sorted(result)


def vp8_program(args, role, core, base):
    out = args.cache / role
    exe = out / "motion-sample"
    if exe.is_file() and (out / "names.json").is_file():
        return exe, json.loads((out / "names.json").read_text()), None
    tree = out / "source"
    out.mkdir(parents=True, exist_ok=True)
    if not tree.is_dir():
        shutil.copytree(base, tree, ignore=shutil.ignore_patterns(".lake"))
        run(["git", "apply", "--whitespace=nowarn", "-"], cwd=tree,
            input=gzip.decompress((ORIGINAL / (role + ".patch.gz")).read_bytes()),
            env={**os.environ, "GIT_CEILING_DIRECTORIES": str(out)})
    port = tree / "ports/ffmpeg/vp8"
    sys.path.insert(0, str(port.parent))
    # Each role supplies its exact picture adapter and checked sources.
    for name in list(sys.modules):
        if name == "vp8" or name.startswith("vp8."):
            del sys.modules[name]
    build_module = module("profile_vp8_" + role, port / "decoder_build.py")
    native = core / ".lake/build/bin/nativeC"
    build = args.vp8_build.resolve() if args.vp8_build else args.cache / "registered-vp8/vive"
    if not (build / "ffmpeg_g").is_file():
        archive = args.archive or args.cache / "n8.1.1.tar.gz"
        if not archive.is_file():
            urlretrieve(f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{FFMPEG}", archive)
        build_module.build(build.parent, archive, native, args.cc, core / "runtime", args.jobs)
    library = build_module.library(out / "link", native, args.cc, core / "runtime")
    obj = out / "sample.o"
    run([args.cc, "-std=c17", "-O3", "-I", build, "-I", build / "src", "-c",
         ORIGINAL / "vp8/experiments/motion_sample.c", "-o", obj])
    recipe = run(["make", "-snW", "libavcodec/libavcodec.a", "V=1", "ffmpeg_g"], cwd=build, text=True)
    link = next(shlex.split(row) for row in reversed(recipe.splitlines()) if " -o ffmpeg_g " in row)
    link = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    index = link.index("ffmpeg_g")
    link[index:index + 1] = [str(exe), str(obj)]
    # FFmpeg's vp8_vive registration is identical in all four sources.
    index = link.index("-lvive_vp8_decoder")
    link[index] = str(library)
    run(link, cwd=build)
    roots = [(entry, port / (mod + ".vive")) for mod, entries in build_module.MODULES.items() for entry in entries]
    names = named_functions(core, args.lean, roots)
    (out / "names.json").write_text(json.dumps(names))
    return exe, names, None


def webp_programs(args, family, roles, core, base):
    historical = module("registered_webp", HERE.parent / "webp/replay.py")
    historical.ROOT = args.repo
    directory = args.cache / ("webp-" + family)
    if not (directory / "build.json").is_file():
        directory.mkdir(parents=True, exist_ok=True)
        staged = directory / "sources/vp8"
        staged.parent.mkdir(exist_ok=True)
        if not staged.exists():
            staged.symlink_to(base, target_is_directory=True)
        args.compiler = core / ".lake/build/bin/nativeC"
        args.stock_build = args.webp_build or directory / "stock-build"
        args.ffmpeg_source = args.ffmpeg_source or (args.webp_build / "src" if args.webp_build else args.cache / "ffmpeg-8.1.1")
        if not (args.ffmpeg_source / "RELEASE").is_file():
            archive = args.archive or args.cache / "n8.1.1.tar.gz"
            if not archive.is_file():
                urlretrieve(f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{FFMPEG}", archive)
            args.ffmpeg_source.mkdir(parents=True, exist_ok=True)
            run(["tar", "-xf", archive, "--strip-components=1", "-C", args.ffmpeg_source])
        # A failed external compile can leave these generated sources before the build receipt.
        for partial in (directory / "patched", *(directory / (role + "-objects") for role in roles)):
            if partial.exists():
                shutil.rmtree(partial)
        historical.prepare(args, ["stock", *roles], directory)
    recipe = json.loads((directory / "build.json").read_text())
    build = Path(recipe["stock_build"])
    flags = recipe["ffmpeg_flags"]
    obj = directory / "pc-sample.o"
    run([args.cc, "-O3", "-std=c17", "-I", build, "-I", build / "src", "-c",
         ORIGINAL / "vp8/experiments/webp_sample.c", "-o", obj])
    libraries = [build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                 *flags["EXTRALIBS-avcodec"], *flags["EXTRALIBS-avutil"]]
    programs = {}
    for role in ("stock", *roles):
        names, category, objects = {}, None, []
        if role != "stock":
            out = directory / (role + "-objects")
            files = {p.stem: p for p in out.glob("*.c") if (out / (p.stem + ".o")).is_file()
                     and re.search(r"\bbool\s+vive_" + re.escape(p.stem) + r"\s*\(", p.read_text())}
            modules = out / "ports/ffmpeg/webp"
            roots = [(entry, path) for path in modules.glob("*.vive")
                     for entry in re.findall(r"^proc (\w+)\b", path.read_text(), re.M) if entry in files]
            name_file = out / "profile-names.json"
            if not name_file.exists():
                name_file.write_text(json.dumps(named_functions(core, args.lean, roots)))
            names = json.loads(name_file.read_text())
            pixels = files["webp_pixels"]
            run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime", "-c", pixels, "-o", pixels.with_suffix(".o")])
            objects = [files[key].with_suffix(".o") for key in sorted(files)] + [out / "decode.o", out / "registered.o"]
            debug = out / "pc-lines"
            debug.mkdir(exist_ok=True)
            category = module("pixel_lines", ORIGINAL / "pixel_sections.py").lines_for_pixels(
                out, core, debug, args.cc, names["webp_pixels.c"])
        exe = directory / (role + "-sample")
        run([args.cc, *flags["LDFLAGS"], "-o", exe, obj, *objects, *libraries], cwd=build)
        programs[role] = (exe, names, category)
    return programs


def observe(program, case, args, temp):
    exe, names, category = program
    mapping = spans(exe, names)
    starts = [row[0] for row in mapping]
    reps = case["repetitions"] if args.full else max(8, case["repetitions"] // 32)
    if args.raw_dir:
        args.raw_dir.mkdir(parents=True, exist_ok=True)
        ips = args.raw_dir / f"{case['source_role']}-{case['decoder']}-{case['input']}-{case['interval_us']}.ips"
    else:
        ips = temp / "pcs.txt"
    if case["decoder"] in ("vp8", "vp8_vive"):
        argv = [exe, case["decoder"], args.vectors / (case["input"] + ".ivf"), str(reps)]
    else:
        argv = [exe, args.images / case["input"], str(reps)]
    verify = run([*argv, str(case["interval_us"]), ips], text=True).strip()
    if case["adler"] not in verify.split():
        raise ValueError(f"original pixel Adler differs: {verify}")
    funcs, sections = Counter(), Counter()
    for line in ips.read_text().splitlines():
        pc = int(line, 16)
        i = bisect_right(starts, pc) - 1
        begin, end, name, owner, symbol = mapping[i] if i >= 0 else (0, 0, "", "", "")
        funcs[name if pc < end else "external or assembly"] += 1
        if category:
            group = category(symbol, pc - begin) if pc < end and owner == "webp_pixels.c" else "outside pixel decoder"
            sections[group] += 1
    if not funcs.total() or funcs.total() != int(verify.split()[-1] if " sampled " in verify else verify.split()[-2]):
        raise ValueError("instruction-pointer samples did not reconcile with the client timer")
    return {**case, "repetitions": reps, "verification": verify, "samples": funcs.total(),
            "functions": dict(funcs.most_common()), "pixel_sections": dict(sections.most_common())}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("family", choices=FAMILIES)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_PROFILE_CACHE", "/tmp/vive-resident-profiles")))
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--vp8-source", type=Path, help="prepared 64e5a9889 registered decoder sources")
    p.add_argument("--motion-core", type=Path, help="built original adfb93360 Core tree")
    p.add_argument("--residual-core", type=Path, help="built original c76fe1936 Core tree")
    p.add_argument("--vp8-build", type=Path, help="prepared FFmpeg 8.1.1 SDK with the original vp8_vive descriptor")
    p.add_argument("--webp-build", type=Path, help="FFmpeg 8.1.1 static SDK with stock WebP")
    p.add_argument("--ffmpeg-source", type=Path)
    p.add_argument("--archive", type=Path)
    p.add_argument("--lean", default="lean")
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="clang")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--cpu", type=int)
    p.add_argument("--vectors", type=Path, default=Path(os.environ.get("VIVE_VP8_VECTORS", "/tmp/vive-profile-vectors")))
    p.add_argument("--images", type=Path, default=Path(os.environ.get("VIVE_WEBP_PROFILE_IMAGES", "/tmp/vive-profile-images")))
    p.add_argument("--full", action="store_true", help="use every original repetition in the registered decoder")
    p.add_argument("--raw-dir", type=Path, help="retain original instruction-pointer samples for each decoder/input/period")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        p.error("the original ucontext instruction-pointer sampler requires Linux x86-64")
    args.cache = args.cache.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)
    data = FAMILIES[args.family]
    media = module("profile_media", HERE.parent / "fetch_media.py")
    if args.family.startswith("vp8"):
        for relative, url in media.MEDIA["vp8"]:
            media.fetch(args.vectors, (Path(relative).name, url))
    else:
        media.fetch(args.images, ("rgb_lena_lossless.webp", media.FATE + "webp/rgb_lena_lossless.webp"))
        media.fetch(args.images, ("test_webp_js.webp", "https://raw.githubusercontent.com/webmproject/libwebp/"
                    "4fa21912338357f89e4fd51cf2368325b59e9bd9/webp_js/test_webp_js.webp"))
    core = issuer(args, data["compiler"] == EARLY)
    os.environ["VIVE_STDLIB"] = str(core / "std")
    base = source_tree(args)
    if args.family.startswith("webp"):
        roles = list(dict.fromkeys(c["source_role"] for c in data["cases"]))
        programs = webp_programs(args, args.family, roles, core, base)
    else:
        programs = {role: vp8_program(args, role, core, base) for role in dict.fromkeys(c["source_role"] for c in data["cases"])}
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix="vive-resident-pcs-") as temp:
        results = []
        for case in data["cases"]:
            role = "stock" if case["decoder"] == "stock" else case["source_role"]
            results.append(observe(programs[role], case, args, Path(temp)))
    report = {"family": args.family, "original_receipt": data["receipt"], "compiler": data["compiler"],
              "sources": data["sources"], "ffmpeg": FFMPEG, "cpu": cpu,
              "mode": "original" if args.full else "bounded", "runs": results}
    output = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
