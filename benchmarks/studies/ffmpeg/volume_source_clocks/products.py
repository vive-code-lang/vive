"""Link the historical fixed-volume providers into the original resident FFmpeg client."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
INPUTS = HERE / "inputs"
DATA = json.loads((INPUTS / "providers.json").read_text())
PORT = Path("ports/ffmpeg/upstream")
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch
from benchmarks.studies.stdlib.utf8_marked.prepare import archive, issuer
from benchmarks.studies.ffmpeg.audio_dispatch.prepare import volume_client
from benchmarks.studies.ffmpeg.swr_simple.products import recipe
sys.path.insert(0, str(HERE.parents[1] / "avutil"))
import registered


def snapshot(repo, cache, rev, paths):
    tree = cache / "sources" / rev
    if not tree.is_dir():
        tree.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=tree.parent) as tmp:
            source = Path(tmp) / "source"
            archive(repo, rev, paths, source)
            source.rename(tree)
    return tree


def stage(args):
    revisions = dict.fromkeys([*DATA["original_commands"].values(), *DATA["known_compiler_pins"].values()])
    sources = {}
    for rev in revisions:
        paths = ["core/runtime"]
        if rev in DATA["original_commands"].values():
            paths += ["ports/ffmpeg/volume.vive", str(PORT / "volume_api.c"), str(PORT / "volume.patch"),
                      str(PORT / "volume_plane.h"), str(PORT / "volume_vive.h")]
        sources[rev] = snapshot(args.repo, args.cache, rev, paths)
    return sources


def stock(args):
    if args.stock_build:
        return args.stock_build.resolve()
    sdk = args.cache / "stock"
    libraries = ["libavfilter/libavfilter.a", "libswresample/libswresample.a", "libavutil/libavutil.a"]
    if all((sdk / name).is_file() for name in libraries):
        return sdk
    sys.path.insert(0, str(ROOT / PORT))
    from volume_build import BASE
    upstream = registered.source(args)
    sdk.mkdir(parents=True, exist_ok=True)
    subprocess.run([upstream / "configure", *BASE, "--cc=" + args.cc], cwd=sdk, check=True)
    subprocess.run(["make", "-j" + str(args.jobs), *libraries], cwd=sdk, env={**os.environ, "MAKEFLAGS": ""}, check=True)
    return sdk


def adapter(args, sdk, source, mode, observed, held_obj=None):
    key = mode + ("-observed" if observed else "-held" if held_obj else "")
    root = args.cache / "adapters" / key
    target = root / "libavfilter/libavfilter.a"
    if target.is_file():
        return root
    ffmpeg = (sdk / "src").resolve()
    overlay = root / "src"
    patched = overlay / "libavfilter/af_volume.c"
    patched.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ffmpeg / "libavfilter/af_volume.c", patched)
    apply_patch(overlay, source / PORT / "volume.patch", "--include=libavfilter/af_volume.c")
    header = INPUTS / "disjoint-volume-plane.h" if mode == "disjoint" else source / PORT / "volume_plane.h"
    shutil.copyfile(header, patched.parent / "volume_plane.h")
    shutil.copyfile(source / PORT / "volume_vive.h", patched.parent / "volume_vive.h")
    (root / "config.h").write_text((sdk / "config.h").read_text() + "\n#define CONFIG_LIBVIVE_VOLUME 1\n")
    obj = root / "af_volume.o"
    if held_obj:
        shutil.copyfile(held_obj, obj)
    else:
        cmd = recipe(sdk, ffmpeg / "libavfilter/af_volume.c", "libavfilter/af_volume.o")
        for i, arg in enumerate(cmd):
            if arg.endswith("/af_volume.c"):
                cmd[i] = patched
            elif arg.endswith("/af_volume.d"):
                cmd[i] = root / "af_volume.d"
        cmd[cmd.index("-o") + 1] = obj
        flags = ["-I", root, "-I", ffmpeg / "libavfilter"]
        if observed:
            flags += ["-Dvive_volume_s16le=observed_volume_s16le",
                      "-Dvive_volume_s16le_copy=observed_volume_s16le_copy"]
        cmd[1:1] = flags
        subprocess.run(cmd, cwd=sdk, check=True)
    for name in ("libswresample", "libavutil"):
        if not (root / name).is_symlink():
            (root / name).symlink_to(sdk / name, target_is_directory=True)
    (root / "ffbuild").mkdir(exist_ok=True)
    cfg = (sdk / "ffbuild/config.mak").read_text()
    (root / "ffbuild/config.mak").write_text(cfg.replace("EXTRALIBS-avfilter=", "EXTRALIBS-avfilter=-lvive_volume "))
    target.parent.mkdir(exist_ok=True)
    temp = target.with_suffix(".tmp.a")
    shutil.copyfile(sdk / "libavfilter/libavfilter.a", temp)
    subprocess.run(["ar", "rcs", temp, obj], check=True)
    temp.replace(target)
    return root


FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
MODULES = {"explicit-loop-unsigned-fortified-copy": "original",
           "mapped-unsigned-fortified-copy": "map", "canonical-map-signed-iso-copy": "signed"}


def compile_provider(args, name, role, dest, sources, lib):
    if args.frozen:
        core = args.core.resolve() if args.core else issuer(args, FROZEN[args.frozen])
        origin = (sources[DATA["original_commands"][MODULES[name]]] / "ports/ffmpeg/volume.vive"
                  if name in MODULES else INPUTS / (name + ".vive"))
        text = origin.read_text()
        module = dest / "volume.vive"
        module.write_text(text.removeprefix("import storage\n") if args.frozen == "after" else text)
        runtime = core / "runtime"
    else:
        with gzip.open(INPUTS / "issued.json.gz", "rt") as f:
            issued = json.load(f)
        runtime = sources[role["runtime"]] / "core/runtime"
    objects = []
    for unit in role["units"]:
        c, obj = dest / unit["source"], dest / unit["object"]
        if args.frozen:
            symbol = "volume_s16le_copy" if "_copy" in c.stem else "volume_s16le"
            with c.open("wb") as sink:
                subprocess.run([core / ".lake/build/bin/nativeC", "export", module, symbol, "vive_" + symbol],
                               stdout=sink, check=True)
            if args.word_row:
                control = dest / "after.c"
                shutil.copyfile(c, control)
                patch = ROOT / "benchmarks/results/2026-11-02-history/variants/audio_volume/word-word.patch"
                apply_patch(dest, patch)
                control.replace(c)
        else:
            c.write_text(issued[unit["key"]])
        subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", c, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", lib, *objects], check=True)


def product(args, name, sdk, sources):
    edition = "after-word-row" if args.word_row else args.frozen or ("held" if args.held_products else "issued")
    dest = args.cache / "actors" / edition / name
    record = dest / "build.json"
    if record.is_file():
        return json.loads(record.read_text())
    start = time.monotonic_ns()
    role = DATA["providers"][name]
    mode = role["adapter"]
    dest.mkdir(parents=True, exist_ok=True)
    lib = dest / "libvive_volume.a"
    held_obj = None
    if args.held_products:
        held = args.held_products / role["original_sdk"] / "link"
        shutil.copyfile(held / lib.name, lib)
        if (held / "af_volume.o").is_file():
            held_obj = held / "af_volume.o"
    else:
        compile_provider(args, name, role, dest, sources, lib)
    source = sources[DATA["original_commands"]["original"]]
    graph = adapter(args, sdk, source, mode, False, held_obj)
    upstream = (sdk / "src").resolve()
    volume_client(args.cc, upstream, graph, dest, dest)
    observed = dest / "observed"
    observed.mkdir(exist_ok=True)
    observed_lib = observed / lib.name
    shutil.copyfile(lib, observed_lib)
    probe = observed / "observe.o"
    subprocess.run([args.cc, "-std=c11", "-O3", "-I", source / PORT, *(["-DDISJOINT"] if mode == "disjoint" else []),
                    "-c", HERE / "observe.c", "-o", probe], check=True)
    subprocess.run(["ar", "rcs", observed_lib, probe], check=True)
    graph_observed = adapter(args, sdk, source, mode, True)
    volume_client(args.cc, upstream, graph_observed, observed, observed)
    result = {"provider": name, "edition": edition, "runtime_revision": FROZEN[args.frozen] if args.frozen else role["runtime"],
              "original_sdk": role["original_sdk"], "adapter": mode, "held_adapter_object": bool(held_obj),
              "binary": str(dest / "volume-api"), "observed": str(observed / "volume-api"),
              "program_bytes": (dest / "volume-api").stat().st_size, "provider_archive_bytes": lib.stat().st_size,
              "provider_build_seconds": (time.monotonic_ns() - start) / 1e9}
    record.write_text(json.dumps(result, indent=2) + "\n")
    return result


def prepare(args, roles):
    if args.word_row and (args.frozen != "after" or set(roles) != {"canonical-map-signed-iso-copy"}):
        raise ValueError("--word-row uses --frozen after with the canonical signed provider")
    if args.frozen:
        missing = [name for name in roles if name not in MODULES and not (INPUTS / (name + ".vive")).is_file()]
        if missing:
            raise ValueError("select a retained Vive source for the frozen compiler, missing " + ", ".join(missing))
    args.cache.mkdir(parents=True, exist_ok=True)
    with registered.lock(args.cache / "product.lock"):
        sources = stage(args)
        sdk = stock(args)
        donor = args.cache / "actors/stock"
        donor.mkdir(parents=True, exist_ok=True)
        image = donor / "volume-api"
        if not image.is_file():
            volume_client(args.cc, (sdk / "src").resolve(), sdk, donor)
        return image, {name: product(args, name, sdk, sources) for name in roles}


def options(parser):
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=lambda x: Path(x).resolve(),
                        default=Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "vive-bench/volume-history")
    parser.add_argument("--stock-build", type=Path, help="prepared stock SDK with the original volume configuration")
    parser.add_argument("--ffmpeg-source", dest="source", type=Path)
    editions = parser.add_mutually_exclusive_group()
    editions.add_argument("--frozen", choices=FROZEN, help="issue a retained Vive root with the named frozen Core")
    parser.add_argument("--word-row", action="store_true", help="apply the published signed Q8 word-access diagnostic")
    parser.add_argument("--core", type=Path, help="prepared matching Core for --frozen")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    editions.add_argument("--held-products", type=lambda x: Path(x).resolve(), help="original Apple SDK group containing the named provider archives")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--jobs", "-j", type=int, default=4)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    options(p)
    p.add_argument("--sources-only", action="store_true")
    p.add_argument("--provider", action="append", choices=DATA["providers"])
    args = p.parse_args()
    if args.sources_only:
        for path in stage(args).values():
            print(path)
    else:
        prepare(args, args.provider or DATA["providers"])
