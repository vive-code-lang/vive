"""Issue the checked header and relink the genuine FFmpeg callback and original clients."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from issuers import HERE, PINS, ROOT, application, archive, prepare

FORMATS = ROOT / "benchmarks/studies/ffmpeg/reservation_products/formats"
sys.path.insert(0, str(FORMATS))
from sdk import apply, recipe, sdk

CLIENTS = HERE / "av1"
UNIT = Path("libavcodec/av1_parse.c")
SYMBOL = "vive_av1_obu_header"
CONTEXTS = ("official/builtin", "git/dvd", "official/dvd", "git/builtin")
PRIMARY = CONTEXTS[:2]
SOURCE_ARMS = ("stock", "external", "local", "changed", "native")
OPTIONS = [
    "--disable-everything", "--disable-doc", "--disable-debug", "--disable-autodetect", "--disable-network",
    "--enable-static", "--disable-shared", "--enable-ffmpeg", "--enable-ffprobe", "--enable-gpl",
    "--enable-protocol=file,pipe", "--enable-demuxer=ivf,mov,obu,av1,mpegps,matroska,mxf",
    "--enable-muxer=ivf,obu,data,mov", "--enable-parser=av1", "--enable-decoder=av1",
    "--enable-bsf=extract_extradata,remove_extradata,dump_extradata,av1_frame_merge,av1_frame_split",
]


def run(argv, **kwargs):
    return subprocess.run(argv, check=True, **kwargs)


def caller_source(work, supplied):
    if supplied:
        return supplied
    directory = work / "registered-source"
    if not directory.is_dir():
        directory.mkdir()
        archive(PINS["av1_caller"], ["ports/ffmpeg/av1_obu"], directory)
    return directory / "ports/ffmpeg/av1_obu"


def issue(args, source, adapter, compiler, runtime, std, role):
    target = args.build / "providers" / role
    target.mkdir(parents=True, exist_ok=True)
    value = role != "grouped"
    symbol = SYMBOL + ("_value" if value else "")
    proc = [source, "av1_obu_header", symbol, *(["--value-root", symbol] if value else [])]
    env = os.environ | {"VIVE_STDLIB": str(std), "LEAN_NUM_THREADS": "1"}
    run([compiler, "export-many", proc[0], target, *proc[1:]], env=env, stdout=subprocess.DEVNULL)
    if role == "external":
        include = f'#include "{symbol}.h"'
    else:
        with (target / "checked.h").open("wb") as output:
            run([compiler, "export-local", "--host-prototypes", *proc], env=env, stdout=output)
        include = '#include "checked.h"'
    text = adapter.read_text()
    text = text[:text.index("#ifdef VIVE_AV1_OBU_LOCAL")] + include + "\n\n" + text[text.index("static inline int ff_vive_parse"):]
    if value:
        body = """    if (!data || length < 0)
        return AVERROR_INVALIDDATA;
    struct vive_av1_obu_header_value_result header = vive_av1_obu_header_value(data, length);
    if (!header.ok)
        return AVERROR_INVALIDDATA;
    *payload = header.out_payload;
    *start = header.out_start;
    *kind = header.out_kind;
    *temporal = header.out_temporal;
    *spatial = header.out_spatial;
    return header.out_total;"""
        first = text.index("    struct {")
        text = text[:first] + body + text[text.index("\n}", first):]
    (target / "av1_obu_adapter.h").write_text(text)
    obj = target / (symbol + ".o")
    run([args.cc, "-O2", "-fPIC", "-I", runtime, "-c", target / (symbol + ".c"), "-o", obj])
    library = target / "libvive_av1_obu.a"
    run(["ar", "rcs", library, obj])
    return target, runtime, obj, library


def providers(args):
    historical = prepare(args.issuers, args.jobs, args.base_source)["value"]
    app = application(args.issuers, args.application)
    caller = caller_source(args.build, args.caller)
    source = caller / "header.vive"
    changed = args.build / "changed-header.vive"
    marker = "  and kind kind 0x0f\n"
    changed.write_text(source.read_text().replace(marker, marker + "  eq kind 1 -> padding layer\npadding:\n  set kind 15\nlayer:\n"))
    adapter = caller / "av1_obu_adapter.h"
    runtime, std = historical.parent / "runtime", app / "core/std"
    result = {role: issue(args, changed if role == "native" else source, adapter, historical, runtime, std, role)
              for role in ("grouped", "external", "local", "native")}
    for role, core in (("before", args.before_core), ("after", args.after_core)):
        if core:
            adapted = args.build / "checked-header.vive"
            adapted.write_text("".join(line for line in source.read_text().splitlines(keepends=True) if line.strip() != "import storage"))
            result[role] = issue(args, adapted if role == "after" else source, adapter, core / ".lake/build/bin/nativeC",
                                 core / "runtime", core / "std", role)
    return result, caller / "ffmpeg.patch"


def stock_sdk(args, context):
    origin, profile = context.split("/")
    if context in args.sdks:
        return args.sdks[context]
    extra = []
    if profile == "dvd":
        from .dvd import prefix
        path = prefix(args)
        os.environ["PKG_CONFIG_PATH"] = str(path / "lib/pkgconfig") + os.pathsep + os.environ.get("PKG_CONFIG_PATH", "")
        extra = ["--enable-libdvdnav", "--enable-libdvdread", "--enable-demuxer=dvdvideo",
                 "--extra-cflags=-I" + str(path / "include"), f"--extra-ldflags=-L{path}/lib -Wl,-rpath,{path}/lib"]
    return sdk(args, origin, "value-header-" + profile, extra, options=OPTIONS)


def member(stock, role, dest, provider, patch):
    tree = dest / "src"
    unit = tree / UNIT
    unit.parent.mkdir(parents=True, exist_ok=True)
    upstream = (stock / "src").resolve()
    shutil.copyfile(upstream / UNIT, unit)
    flags = ["-I" + str(upstream / UNIT.parent)]
    if role == "changed":
        field = "obu->type        = type;"
        unit.write_text(unit.read_text().replace(field, "obu->type        = type == 1 ? 15 : type;"))
    else:
        apply(tree, patch, "--exclude=configure")
        include, runtime, _, _ = provider
        flags += ["-DCONFIG_LIBVIVE_AV1_OBU=1", "-I" + str(include), "-I" + str(runtime)]
    original = "src/" + str(UNIT)
    obj = dest / "av1_parse.o"
    argv = recipe(stock, str(UNIT.with_suffix(".o")), original)
    argv[1:1] = flags
    argv[argv.index(original)] = str(unit)
    for option, value in (("-o", obj), ("-MF", obj.with_suffix(".d")), ("-MT", obj)):
        argv[argv.index(option) + 1] = str(value)
    run(argv, cwd=stock)
    imports = [line.split()[-1] for line in subprocess.check_output(["nm", "-u", obj], text=True).splitlines()
               if " U vive_av1_" in line]
    expected = [SYMBOL + "_value"] if role == "external" else []
    if imports != expected:
        raise ValueError((role, imports, expected))
    return obj, imports


def link(stock, dest, member_object, library, client=None, flags=()):
    argv = recipe(stock, "ffmpeg_g", "libavformat/libavformat.a")
    argv[argv.index("-o") + 1] = str(dest)
    inputs = [str(member_object)] if member_object else []
    if client:
        obj = dest.with_suffix(".o")
        run([argv[0], "-O2", "-I", stock, "-I", stock / "src", *flags, "-c", client, "-o", obj])
        argv = [word for word in argv if not (word.startswith("fftools/") and word.endswith(".o"))]
        inputs.append(str(obj))
    argv[1:1] = inputs
    if library:
        argv.append(str(library))
    run(argv, cwd=stock)


def text_bytes(obj):
    lines = subprocess.check_output(["size", "-A", obj], text=True).splitlines()
    return sum(int(row.split()[1]) for row in lines if re.match(r"^\.text(?:\s|\.)", row))


def build(args):
    args.build.mkdir(parents=True, exist_ok=True)
    all_providers, patch = providers(args)
    stock = {context: stock_sdk(args, context) for context in args.contexts}
    frozen = tuple(role for role in ("before", "after") if role in all_providers)
    artifacts = []
    for context, sdk_root in stock.items():
        dvd = "#define CONFIG_LIBDVDNAV 1" in (sdk_root / "config.h").read_text()
        if dvd != context.endswith("/dvd"):
            raise ValueError(f"{context} SDK has the wrong DVD configuration")
        root = args.build / "issued" / context
        for role in (*SOURCE_ARMS, *(("grouped", *frozen) if context in PRIMARY else ())):
            dest = root / role
            dest.mkdir(parents=True, exist_ok=True)
            provider = all_providers.get(role)
            obj, imports = (None, []) if role == "stock" else member(sdk_root, role, dest, provider, patch)
            library = provider[3] if provider else None
            if role != "grouped":
                link(sdk_root, dest / "stream", obj, library, CLIENTS / "stream.c")
                if context in PRIMARY:
                    link(sdk_root, dest / "ffmpeg", obj, library)
            if context in PRIMARY and role not in ("changed", "native"):
                link(sdk_root, dest / "clock", obj, library, CLIENTS / "profile.c", ["-DVIVE_PROFILE_CLOCK"])
                link(sdk_root, dest / "profile", obj, library, CLIENTS / "profile.c")
            actual = obj or sdk_root / UNIT.with_suffix(".o")
            artifacts.append({"context": context, "role": role, "member_bytes": actual.stat().st_size,
                              "member_text": text_bytes(actual), "imports": imports,
                              "linked": {name: {"bytes": (dest / name).stat().st_size, "text": text_bytes(dest / name)}
                                         for name in ("ffmpeg", "stream", "clock", "profile") if (dest / name).is_file()}})
        print(f"linked {context}", file=sys.stderr, flush=True)
    external = all_providers["external"]
    sdk_root = next(iter(stock.values()))
    run([args.cc, "-O2", "-fPIC", "-shared", "-I", sdk_root, "-I", sdk_root / "src",
         CLIENTS / "reference.c", external[2], "-o", args.build / "header-oracle.so"])
    receipt = {"contexts": list(stock), "frozen": frozen, "members": artifacts,
               "providers": {role: {"C_bytes": sum(p.stat().st_size for p in item[0].glob("*.c")),
                                    "object_bytes": item[2].stat().st_size, "object_text": text_bytes(item[2])}
                             for role, item in all_providers.items()}}
    (args.build / "build.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt
