#!/usr/bin/env python3
"""Build the measured WavPack registrations from public Vive and FFmpeg source."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PORTS = {
    "8cd": "8cd34f00de34247806aac8dd3cf488df2de63033", "0e829": "0e829a508db9f9449c71552436dd02e7e9335f22",
    "baseline": "224169b907dbce076cf9795de34240feb191de7a", "range": "7f562187ac66a7a1e8d28bca6c3ac58eb66775e6",
    "view": "dcfa450247348e8ed74a9f09db132027c034aba5", "channel": "9577ed4733c62667832d85022334c8d49c885f83",
    "flags": "9eaab149b9052ae1304e1e8fd8791d9b81d85dc3",
}
ISSUERS = {"2b90": "2b90fe847c47ed09970c2d578224f43d0b205c3b", "807e": "807e3f11436782c8bb3d8e1afc23a2dde93aed33",
           "c82": PORTS["baseline"]}
FLAGS = ["--disable-everything", "--disable-autodetect", "--disable-debug", "--disable-doc", "--disable-network",
         "--disable-ffplay", "--enable-zlib", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe,md5",
         "--enable-demuxer=wv,matroska,wav,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le",
         "--enable-muxer=wv,wav,matroska,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le,framecrc,framemd5,md5,null",
         "--enable-decoder=wavpack,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le",
         "--enable-encoder=wavpack,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le", "--enable-filter=aresample,aformat,anull,atrim"]


def stage(repo, dest, revision, paths, patch=None):
    if (dest / "revision").is_file():
        return
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        tree = Path(tmp) / "tree"
        tree.mkdir()
        archive = Path(tmp) / "source.tar"
        subprocess.run(["git", "-C", repo, "archive", "--output", archive, revision, "LICENSE", "NOTICE", *paths], check=True)
        subprocess.run(["tar", "-xf", archive, "-C", tree], check=True)
        if patch:
            subprocess.run(["git", "apply", "--whitespace=nowarn", patch], cwd=tree, check=True,
                           env=dict(os.environ, GIT_CEILING_DIRECTORIES=tmp))
        (tree / "revision").write_text(("5e9f4a6dd44db80f158c0e5fa89bfe927a99a112" if patch else revision) + "\n")
        tree.rename(dest)


def media(dest, local):
    names = {"chorusnoise.wav": "audio-reference/chorusnoise_2ch_44kHz_s16.wav"}
    for name in ("num_channels/mono_16bit_int.wv", "lossy/4.0_24-bit.wv", "lossy/2.0_32-bit_float.wv",
                 "special/false_stereo.wv", "special/zero_lsbs.wv", "lossless/dsd.wv"):
        names["wavpack/"+name] = "wavpack/"+name
    for name, remote in names.items():
        target = dest/name
        if target.is_file():
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        part = target.with_suffix(target.suffix + ".part")
        if local:
            shutil.copyfile(local / remote, part)
        else:
            with urlopen("https://fate-suite.ffmpeg.org/" + remote) as src, part.open("wb") as out:
                shutil.copyfileobj(src, out)
        part.rename(target)


def worker(port_root, core, archive, dest, cc, jobs):
    port = port_root / "ports/ffmpeg"
    sys.path[:0] = [str(port/"upstream"), str(port)]
    from upstream.build import prepare
    start = time.monotonic_ns()
    dest.mkdir(parents=True, exist_ok=True)
    original = dest / "original"
    prepare(original, archive)
    source, flags = original, [*FLAGS, "--cc=" + cc]
    if core:
        import media_build as registered
        from upstream.packages import add_native_options
        names = {"wavpack-encode", "wavpack-decode", "wv-format", "wv-mux"}
        packages = [p for p in registered.PACKAGES if p.feature in names]
        if {p.feature for p in packages} != names:
            raise ValueError("the four registered WavPack packages are required")
        registered.PACKAGES = packages
        registered.PATCHES = {p.feature: p.upstream_patch for p in packages}
        registered.CALLERS = {p.caller: p.roots for p in packages}
        registered.NATIVE_PREREQUISITES = registered.CODEC_PATCHES = registered.UPSTREAM_FIXES = ()
        registered.PATCH_BASE = {}
        link = dest / "link"
        link.mkdir(exist_ok=True)
        for p in packages:
            p.library(link, core/".lake/build/bin/nativeC", cc, port_root/"core/runtime")
        source = dest/"registered"
        marker = dest / "patches-applied"
        if not marker.is_file():
            shutil.copytree(original, source, symlinks=True, dirs_exist_ok=True)
            registered.apply_patches(original, source, dest)
            marker.touch()
        add_native_options(flags, packages)
        flags += ["--enable-libvive-" + p.feature for p in packages]
        flags += ["--extra-cflags=" + " ".join("-I"+str(p) for p in [link, *[port/pkg.directory for pkg in packages]]),
                  "--extra-ldflags=-L" + str(link)]
    with (dest/"build.log").open("w") as log:
        if not (dest/"config.h").is_file(): subprocess.run([source/"configure", *flags], cwd=dest, stdout=log, stderr=subprocess.STDOUT, check=True)
        subprocess.run(["make", "-j"+str(jobs), "ffmpeg", "ffprobe"], cwd=dest, stdout=log, stderr=subprocess.STDOUT, check=True)
    (dest/"build.json").write_text(json.dumps({"source": str(port_root), "issuer": str(core) if core else None,
            "ffmpeg_archive": str(archive), "flags": flags, "build_wall_ns": time.monotonic_ns()-start,
            "ffmpeg_bytes": (dest/"ffmpeg").stat().st_size}, indent=2)+"\n")


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "_build":
        source, core, archive, destination, cc, jobs = sys.argv[2:]
        issuer = Path(core) if core != "-" else None
        worker(Path(source), issuer, Path(archive), Path(destination), cc, int(jobs))
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("sources", "issuers", "media", "build"))
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--fate", type=Path, help="local upstream FATE samples tree")
    parser.add_argument("--ffmpeg", action="append", default=[], metavar="ORIGIN=ARCHIVE",
                        help="git or official FFmpeg 8.1.1 source")
    parser.add_argument("--role", action="append", help="stock, flags, baseline, view, range, channel, or 8cd/807e etc.")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    base = args.cache.resolve() / "wavpack"
    if args.action == "media":
        media(base / "media", args.fate)
        return
    if args.action == "issuers":
        for name, revision in ISSUERS.items():
            destination = base / "issuers" / name
            stage(args.repo, destination, revision, ["core"])
            subprocess.run(["lake", "build", "nativeC"], cwd=destination / "core", check=True)
        return
    for name, revision in PORTS.items():
        patch = HERE / "ports/final-flags.patch" if name == "flags" else None
        stage(args.repo, base / "sources" / name, revision, ["ports/ffmpeg", "core/runtime", "core/std"], patch)
    if args.action == "sources":
        return
    if not args.ffmpeg:
        parser.error("build requires --ffmpeg official=ARCHIVE and/or --ffmpeg git=ARCHIVE")
    roles = {"stock": ("0e829", None, Path("stock"))}
    for application in ("8cd", "0e829"):
        for issuer in ("2b90", "807e"):
            name = application + "/" + issuer
            roles[name] = application, issuer, Path("encode") / application / issuer
    for application in ("baseline", "range", "view", "channel", "flags"):
        roles[application] = application, "c82", Path("decode") / application
    for specification in args.ffmpeg:
        origin, archive = specification.split("=", 1)
        if origin not in ("git", "official"):
            parser.error("the FFmpeg origin must be git or official")
        for role in args.role or roles:
            if role not in roles:
                parser.error("unknown product role " + role)
            application, issuer, subdirectory = roles[role]
            core = base / "issuers" / issuer / "core" if issuer else "-"
            subprocess.run([sys.executable, __file__, "_build", base / "sources" / application, core,
                            Path(archive).resolve(), base / subdirectory / origin, args.cc, str(args.jobs)], check=True)


if __name__ == "__main__":
    main()
