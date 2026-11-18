"""Build checked AVC/HEVC bitstream filters into the original FFmpeg tools."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from upstream.build import prepare

SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
COMMON = ["--disable-everything", "--disable-autodetect", "--disable-network", "--disable-doc", "--disable-debug",
          "--disable-ffplay", "--enable-ffprobe", "--enable-ffmpeg", "--enable-protocol=file,pipe",
          "--enable-encoder=rawvideo,wrapped_avframe,pcm_s16le", "--enable-filter=scale,format,anull,null"]


def library(here, out, core, native, cc, cflags, local, groups, header, macro, *, extra_headers=()):
    out.mkdir(exist_ok=True, parents=True)
    adapter = here.name + "_adapter.h"
    for name in (header, adapter):
        shutil.copyfile(here/name, out/name)
    for dependency in extra_headers:
        shutil.copyfile(dependency, out/dependency.name)
    if local:
        from avutil.local_exports import embed_exports
        entries = [(here/file, names, True) for file, names in groups.items()]
        embed_exports(out/adapter, native, core/"runtime", macro, header, entries)
    objects = []
    for file, names in groups.items():
        module = here/file
        pairs = [arg for name in names for arg in (name, "vive_" + name)]
        subprocess.run([native, "export-many", module, out, *pairs, "--trust-foreign-module", module], check=True)
        for name in names:
            unit = out/("vive_" + name + ".c")
            obj = unit.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", *cflags, "-I", core/"runtime",
                            "-include", here/header, "-c", unit, "-o", obj], check=True)
            objects.append(obj)
    archive = out/("libvive_" + here.name + ".a")
    with TemporaryDirectory(dir=out) as staging:
        fresh = Path(staging) / archive.name
        subprocess.run(["ar", "rcs", fresh, *objects], check=True)
        fresh.replace(archive)
    return archive


def check_registered_exports(target, unit, groups, local):
    obj = target / "libavcodec" / (unit + ".o")
    symbols = subprocess.check_output(["nm", "-u", obj], text=True).splitlines()
    imports = {s.split()[-1].lstrip("_") for s in symbols if s.split()}
    exported = {"vive_" + name for names in groups.values() for name in names}
    actual = imports & exported
    if actual != (set() if local else exported):
        raise ValueError(f"{obj} imported {sorted(actual)} with local exports {local}")


def registered(a, here, components, build_library, *, unit=None, groups=None,
               programs=("ffprobe", "ffmpeg"), version3=True, feature=None, companions=()):
    out, core = a.out.resolve(), a.core.resolve()
    out.mkdir(exist_ok=True, parents=True)
    src, target = out/("src-" + a.mode), out/a.mode
    prepare(src, a.archive.resolve())
    target.mkdir(exist_ok=True)
    env = os.environ | {"GIT_CEILING_DIRECTORIES":str(out)}
    san = SAN if a.sanitize else []
    cflags, ldflags = list(san), list(san)
    flags = [*COMMON, *components, "--cc=" + a.cc]
    if a.mode == "vive":
        link = out/"link"
        native = a.native or core/".lake/build/bin/nativeC"
        build_library(link, core, native, a.cc, san, a.local_exports)
        patch = here/"ffmpeg.patch"
        feature = feature or here.name.replace("_", "-")
        if companions:
            from upstream.media_build import HERE as upstream, apply_patches
            stock = out/"src-stock"
            prepare(stock, a.archive.resolve())
            features = {pkg.feature: pkg.upstream_patch for pkg in companions}
            features[feature] = os.path.relpath(patch.with_suffix(""), upstream)
            fixes = [upstream / (fix + ".patch") for pkg in companions for fix in pkg.upstream_fixes]
            overlays = [upstream / (name + ".patch") for name in features.values()]
            apply_patches(stock, src, out, features=features, patches=[*fixes, *overlays])
            for pkg in companions:
                pkg.library(link, native, a.cc, core/"runtime")
                flags.append("--enable-libvive-" + pkg.feature)
        elif subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        if version3:
            flags.append("--enable-version3")
        flags.append("--enable-libvive-" + feature)
        cflags += ["-I" + str(link)]
        ldflags += ["-L" + str(link)]
    if cflags:
        flags.append("--extra-cflags=" + " ".join(cflags))
    if ldflags:
        flags.append("--extra-ldflags=" + " ".join(ldflags))
    subprocess.run([src/"configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", "-j" + str(a.jobs), *programs], cwd=target, env=env, check=True)
    if unit and a.mode == "vive":
        check_registered_exports(target, unit, groups, a.local_exports)


def options(here, description):
    p = argparse.ArgumentParser(description=description)
    p.add_argument("mode", choices=("stock", "vive"))
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--core", type=Path, default=Path(__file__).resolve().parents[3]/"core")
    p.add_argument("--native", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--local-exports", action="store_true",
                   help="compile checked functions in the registered FFmpeg translation unit")
    p.add_argument("-j", dest="jobs", type=int, default=8)
    return p.parse_args()
