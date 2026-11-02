"""Replay archived WebP lossless decoders through FFmpeg's registered AVCodec."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from prepare import stage as stage_ffmpeg_sources

SOURCE_BASE = "f57f315639bdfcb476a3c0efde4c636620bd07b6"
DECODER_FILES = ("bits.vive", "decode.c", "encode.vive", "entropy.vive", "huffman.vive", "output.vive",
                 "predict.vive", "read.vive", "render.vive", "transforms.vive", "webp.h")
RUNTIME_HEADERS = ("values.h", "allocation.h")
PACKET_SOURCE = "64e5a9889"
REVISIONS = {
    "initial": "ea763d64f4ece412df9456e844f238f2f5e7a54e",
    "prefix": "71cd8db60d159a6ccb349ec9197b8ec8b0155dbc",
    "predict-control": "b93c4e5c6492dd508eaf44021931224063520709",
    "predict-selected": "9cf49c03af5462567828ba0aec2e15df89146c95",
}
ROLES = {
    "transform": ["stock", "initial"],
    "prefix": ["stock", "initial", "prefix"],
    "predictor": ["stock", "predict-control", "rows", "packed", "predict-selected"],
}


def run(argv, **kwargs):
    result = subprocess.run([str(x) for x in argv], capture_output=True, **kwargs)
    if result.returncode:
        raise RuntimeError((argv, result.stderr.decode(errors="replace")[-2400:]))
    return result.stdout


def source(role, out, core, packet_sources):
    for directory, names in (("ports/ffmpeg/webp", DECODER_FILES), ("core/runtime", RUNTIME_HEADERS)):
        (out / directory).mkdir(parents=True)
        for name in names:
            data = run(["git", "-C", ROOT, "show", f"{SOURCE_BASE}:{directory}/{name}"])
            (out / directory / name).write_bytes(data)
    webp = out / "ports/ffmpeg/webp"
    vp8 = out / "ports/ffmpeg/vp8"
    vp8.mkdir()
    (vp8 / "vp8_webp_lossless.h").write_bytes((packet_sources / "ports/ffmpeg/vp8/vp8_webp_lossless.h").read_bytes())
    (webp / "riff.vive").write_bytes((packet_sources / "ports/ffmpeg/webp/riff.vive").read_bytes())

    def apply(name):
        run(["git", "apply", "--whitespace=nowarn", HERE / "sources" / (name + ".patch")],
            cwd=out, env={**os.environ, "GIT_CEILING_DIRECTORIES": str(out.resolve().parent)})

    apply("initial")
    if role != "initial":
        apply("prefix")
    if role in ("rows", "packed", "predict-selected"):
        predictor = webp / "predict.vive"
        old = predictor.read_text()
        apply("predictor")
        if role != "predict-selected":
            new = predictor.read_text()
            old_boundary = old.index("proc webp_restore_predict")
            new_boundary = new.index("# Add the four residual channels")
            hybrid = old[:old_boundary] + new[new_boundary:] if role == "rows" else new[:new_boundary] + old[old_boundary:]
            predictor.write_text(hybrid)

    for name in RUNTIME_HEADERS:
        (webp / name).write_bytes((out / "core/runtime" / name).read_bytes())
    explicit_storage = "import storage" in (core / "std/bit_reader.vive").read_text().splitlines()
    if not explicit_storage:
        for module in webp.glob("*.vive"):
            lines = module.read_bytes().splitlines(keepends=True)
            module.write_bytes(b"".join(line for line in lines if line.rstrip() != b"import storage"))
    return webp, vp8


def ffmpeg_flags(build, work):
    config = work / "ffmpeg-flags.mk"
    variables = ("CC", "CPPFLAGS", "CFLAGS", "LDFLAGS", "EXTRALIBS-avcodec", "EXTRALIBS-swresample", "EXTRALIBS-avutil")
    config.write_text("include ffbuild/config.mak\nflags:\n" + "".join(
        "\t@printf '%s\\n' \"$(" + variable + ")\"\n" for variable in variables))
    lines = run(["make", "-s", "-f", config, "flags"], cwd=build).decode().splitlines()
    return dict(zip(variables, [shlex.split(line) for line in lines], strict=True))


def stock_build(args, directory):
    build = args.stock_build.resolve()
    ffsource = (args.ffmpeg_source or build / "src").resolve()
    if (ffsource / "RELEASE").read_text().strip() != "8.1.1":
        raise ValueError("the registered client requires the pinned FFmpeg 8.1.1 source")
    config = build / "config_components.h"
    if (build / "libavcodec/libavcodec.a").is_file() and (build / "libavutil/libavutil.a").is_file() and config.is_file():
        if "#define CONFIG_WEBP_DECODER 1" in config.read_text():
            return build, ffsource
    build = directory / "stock-build"
    build.mkdir()
    run([ffsource / "configure", "--cc=" + args.cc, "--disable-everything", "--disable-autodetect", "--disable-doc",
         "--disable-debug", "--disable-programs", "--disable-avdevice", "--disable-avfilter", "--disable-avformat",
         "--disable-swresample", "--disable-swscale", "--disable-network", "--enable-decoder=webp",
         "--enable-static", "--disable-shared"], cwd=build)
    run(["make", "-j" + str(args.jobs), "libavcodec/libavcodec.a", "libavutil/libavutil.a"], cwd=build)
    return build, ffsource


def prepare(args, roles, directory):
    build, ffsource = stock_build(args, directory)
    flags = ffmpeg_flags(build, directory)
    includes = ["-I", build, "-I", ffsource]
    libraries = [build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                 *flags["EXTRALIBS-avcodec"], *flags["EXTRALIBS-avutil"]]
    resampler = build / "libswresample/libswresample.a"
    if resampler.is_file():
        # A full FFmpeg build links its built-in Opus decoder against swresample.
        libraries.insert(1, resampler)
        libraries.extend(flags["EXTRALIBS-swresample"])
    client = directory / "client.o"
    run([args.cc, "-std=c11", "-O3", *includes, "-c", HERE / "client.c", "-o", client])
    packet_sources = stage_ffmpeg_sources(ROOT, directory / "sources", "vp8")
    packet = packet_sources / "ports/ffmpeg/vp8"
    patched = directory / "patched/libavcodec"
    patched.mkdir(parents=True)
    (patched / "webp.c").write_bytes((ffsource / "libavcodec/webp.c").read_bytes())
    patch = (packet / "webp_lossless.patch").read_bytes()
    patch = patch[patch.index(b"--- a/libavcodec/webp.c"):]
    run(["patch", "-s", "-p1"], cwd=patched.parent, input=patch)
    for role in roles:
        objects = []
        if role != "stock":
            out = directory / (role + "-objects"); out.mkdir()
            webp, vp8 = source(role, out, args.core, packet_sources)
            required = {symbol.removeprefix("vive_") for symbol in re.findall(r"\b(vive_webp_\w+)\(", (webp / "decode.c").read_text())}
            required.add("webp_vp8l_header")
            for module in webp.glob("*.vive"):
                for name in re.findall(r"^proc (\w+)\b", module.read_text(), re.M):
                    if name not in required:
                        continue
                    required.remove(name)
                    unit, obj = out / (name + ".c"), out / (name + ".o")
                    unit.write_bytes(run([args.compiler, "export", module, name, "vive_" + name]))
                    run([args.cc, "-std=c11", "-O3", "-I", args.core / "runtime", "-c", unit, "-o", obj])
                    objects.append(obj)
            if required:
                raise ValueError(("unresolved archived decoder roots", role, sorted(required)))
            host, registered = out / "decode.o", out / "registered.o"
            run([args.cc, "-O3", "-std=c11", "-I", webp, "-c", webp / "decode.c", "-o", host])
            # Supplying the patched descriptor before the stock archive keeps the original avcodec_find_decoder registry.
            run([*flags["CC"], *flags["CPPFLAGS"], "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec", *flags["CFLAGS"], *includes, "-I", ffsource / "libavcodec",
                 "-I", vp8, "-DCONFIG_LIBVIVE_WEBP_LOSSLESS=1", "-c", patched / "webp.c", "-o", registered], cwd=build)
            objects.extend([host, registered])
            if role == "predict-selected":
                probe = out / "predict-modes.c"
                probe.write_bytes((packet / "experiments/webp_predict_modes.c").read_bytes())
                observed, real = out / "observe.o", out / "real-predict.o"
                run([args.cc, "-std=c11", "-O3", "-D__wrap_vive_webp_restore_predict=vive_webp_restore_predict",
                     "-c", probe, "-o", observed])
                run([args.cc, "-std=c11", "-O3", "-Dvive_webp_restore_predict=__real_vive_webp_restore_predict",
                     "-I", args.core / "runtime", "-c", out / "webp_restore_predict.c", "-o", real])
                others = [obj for obj in objects if obj != out / "webp_restore_predict.o"]
                run([args.cc, *flags["LDFLAGS"], "-o", directory / "predict-modes", client,
                     observed, real, *others, *libraries], cwd=build)
        exe = directory / role
        run([args.cc, *flags["LDFLAGS"], "-o", exe, client, *objects, *libraries], cwd=build)
        symbols = run(["nm", "-g", exe])
        assert b"ff_webp_decoder" in symbols
        if role != "stock":
            assert all(name in symbols for name in (b"webp_decode_argb_frame", b"vive_webp_pixels", b"vive_webp_vp8l_header"))
    (directory / "build.json").write_text(json.dumps({"roles": roles, "revisions": REVISIONS,
        "source_base": SOURCE_BASE, "packet_source": PACKET_SOURCE,
        "ffmpeg": "8.1.1", "compiler": str(args.compiler), "core": str(args.core),
        "stock_build": str(build), "ffmpeg_flags": flags}, indent=2) + "\n")


def fixtures(family, args, work):
    source = ROOT / "ports/ffmpeg/webp"
    sys.path.insert(0, str(source))
    spec = importlib.util.spec_from_file_location("webp_fixtures", source / "decode_fixtures.py")
    recipes = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(recipes)
    originals = ["rgb_lossless", "rgb_lena_lossless"]
    if family == "transform":
        originals.append("dual_transform")
    pictures = {name: args.samples / (name + ".webp") for name in originals}
    if family in ("prefix", "predictor") and not args.skip_large:
        pictures["webp-js"] = args.large
    controlled = dict(recipes.valid())
    if family == "prefix":
        b = recipes.Bits(); b.put(0, 3)
        lengths = {symbol: min(symbol + 1, 15) for symbol in range(16)}
        recipes.normal(b, lengths)
        for symbol in (17, 33, 255, 0):
            recipes.simple(b, [symbol])
        codes = recipes.canonical(lengths)
        for i in range(32 * 24):
            b.prefix(*codes[i % 16])
        selected = {"mixed-huffman-lengths": recipes.packet(b, 32, 24)}
    elif family == "predictor":
        selected = {name: data for name, data in controlled.items() if name.startswith("predict-")}
    else:
        selected = {name: data for name, data in controlled.items() if name.startswith(("ordered-", "indices-"))}
    for name, data in selected.items():
        pictures[name] = work / (name + ".webp")
        pictures[name].write_bytes(data)
    return pictures


def replay(args, directory, work):
    version = run([args.ffmpeg, "-version"]).decode().splitlines()[0]
    if not version.startswith("ffmpeg version 8.1.1 "):
        raise ValueError("expected an independent FFmpeg 8.1.1 rawvideo oracle")
    summary = []
    historical_modes = json.loads((HERE / "sources/predictor-modes.json").read_text())
    for family in ROLES if args.family == "all" else [args.family]:
        roles = ROLES[family]
        frame_rows = []
        for name, packet in fixtures(family, args, work).items():
            gold = work / (name + ".argb")
            gold.write_bytes(run([args.ffmpeg, "-v", "error", "-nostdin", "-threads", "1", "-i", packet,
                                  "-frames:v", "1", "-pix_fmt", "argb", "-threads:v", "1", "-f", "rawvideo", "pipe:1"]))
            observed = []
            # Check complete active pixels for every role before measuring the first one.
            for role in roles:
                w, h, n, wall, cpu = map(int, run([directory / role, packet, gold, 0]).split())
                assert n == wall == cpu == 0 and w * h * 4 == gold.stat().st_size
            for block in range(len(roles) if args.blocks is None else args.blocks):
                order = roles[block % len(roles):] + roles[:block % len(roles)]
                if (block // len(roles)) % 2:
                    order.reverse()
                for position, role in enumerate(order):
                    w, h, calls, wall, cpu = map(int, run([directory / role, packet, gold, args.calls]).split())
                    assert calls == args.calls and wall > 0 and cpu > 0
                    observed.append({"block": block, "position": position, "arm": role, "calls": calls, "wall_ns": wall, "cpu_ns": cpu})
            row = {"packet": name, "dimensions": [w, h], "argb_bytes": gold.stat().st_size, "samples": observed}
            if family == "predictor":
                probe = subprocess.run([directory / "predict-modes", packet, gold, "0"], text=True,
                                       capture_output=True, check=True)
                modes = []
                for line in probe.stderr.splitlines():
                    if line.startswith("predict "):
                        _, grid, tile, *counts = line.split()
                        width, height = map(int, grid.split("x"))
                        counts = list(map(int, counts))
                        assert len(counts) == 14 and sum(counts) == (width - 1) * (height - 1)
                        modes.append({"grid": grid, "tile_log2": int(tile), "mode_pixel_count": counts})
                retained = historical_modes.get(packet.name)
                if retained:
                    assert any(cell["grid"] == retained["grid"] and cell["tile_log2"] == retained["tile_log2"]
                               and cell["mode_pixel_count"] == retained["mode_pixel_count"] for cell in modes)
                if name.startswith("predict-"):
                    mode = int(name.removeprefix("predict-"))
                    assert modes and all(cell["mode_pixel_count"][mode] == sum(cell["mode_pixel_count"]) for cell in modes)
                row["predictor_modes"] = modes
            frame_rows.append(row)
        damaged = work / "truncated.webp"
        damaged.write_bytes((args.samples / "rgb_lossless.webp").read_bytes()[:18])
        for role in roles:
            run([directory / role, damaged, "--refuse", 0])
        summary.append({"family": family, "roles": roles, "frames": frame_rows, "checked_refusals": len(roles)})
    return {"stock_oracle": version, "registered_build": json.loads((directory / "build.json").read_text()), "families": summary}


def main():
    common = Path(run(["git", "-C", ROOT, "rev-parse", "--path-format=absolute", "--git-common-dir"]).decode().strip()).parent
    reference = common / ".research-cache/ffmpeg/webp-lossless/reference"
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("family", choices=(*ROLES, "all"))
    native = ROOT / "core/.lake/build/bin/nativeC"
    p.add_argument("--compiler", type=Path, default=os.getenv("NATIVE_C", native if native.is_file() else common / "core/.lake/build/bin/nativeC"))
    p.add_argument("--core", type=Path, help="matching Core source and runtime when nativeC is installed separately")
    p.add_argument("--stock-build", type=Path, default=os.getenv("VIVE_WEBP_FFMPEG_BUILD", reference / "stock"))
    p.add_argument("--ffmpeg-source", type=Path, default=os.getenv("VIVE_WEBP_FFMPEG_SOURCE"),
                   help="pinned FFmpeg 8.1.1 source when separate from the stock build's src link")
    p.add_argument("--ffmpeg", type=Path, default=os.getenv("VIVE_WEBP_FFMPEG", reference / "stock/ffmpeg"))
    p.add_argument("--samples", type=Path, default=os.getenv("VIVE_WEBP_FATE", reference / "fate-suite/webp"))
    p.add_argument("--large", type=Path, default=os.getenv("VIVE_WEBP_GOOGLE",
        reference / "libwebp-4fa21912338357f89e4fd51cf2368325b59e9bd9/webp_js/test_webp_js.webp"))
    p.add_argument("--skip-large", action="store_true", help="omit the 2048×396 Google packet from a quick prefix or predictor replay")
    p.add_argument("--cc", default=os.getenv("CC", "clang"))
    p.add_argument("--jobs", type=int, default=2, help="jobs for a minimal stock archive build if prepared libraries are absent")
    p.add_argument("--calls", type=int, default=4)
    p.add_argument("--blocks", type=int, help="defaults to one complete rotation per family, zero verifies frames without reading a clock")
    build_group = p.add_mutually_exclusive_group()
    build_group.add_argument("--prepare", type=Path, help="prepare clients in a new directory and exit")
    build_group.add_argument("--prepared", type=Path, help="reuse clients from an explicit preparation")
    a = p.parse_args()
    a.core = (a.core or a.compiler.absolute().parent.parent.parent.parent).resolve()
    a.compiler = a.compiler.resolve()
    if (a.blocks is not None and a.blocks < 0) or a.calls < 1 or a.jobs < 1:
        p.error("blocks must be nonnegative and calls and jobs positive")
    roles = list(dict.fromkeys(role for name in ROLES if a.family in (name, "all") for role in ROLES[name]))
    if a.prepare:
        directory = a.prepare.resolve(); directory.mkdir(parents=True)
        prepare(a, roles, directory)
        print(directory / "build.json")
        return
    with tempfile.TemporaryDirectory(prefix="vive-webp-history-") as temp:
        work = Path(temp).resolve()
        if a.prepared:
            directory = a.prepared.resolve()
        else:
            directory = work / "clients"; directory.mkdir()
            prepare(a, roles, directory)
        print(json.dumps(replay(a, directory, work)))


if __name__ == "__main__":
    main()
