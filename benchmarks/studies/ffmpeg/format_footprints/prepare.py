"""Restore the original format sources and build the products used for footprint observations."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import urllib.request

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hybrid import build as build_hybrid

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
CACHE = Path(os.environ.get("VIVE_BENCH_FFMPEG_FORMAT_FOOTPRINTS", REPO / ".research-cache/benchmarks/ffmpeg-format-footprints"))
UPSTREAM = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
ROLES = {
    "image2": ("0316e1041591dc4266f245edd2f4c2fdbb62d839", ("ports/ffmpeg", "core/runtime", "core/std")),
    "imagepipe": ("2850ab0bd2615e3a9698b2d3042686fa9da6ba8e", ("ports/ffmpeg/imagepipe", "ports/ffmpeg/upstream", "ports/ffmpeg/reference.py",
                    "ports/ffmpeg/jpeg_probe_markers.vive", "core/std")),
    "mov-helper": ("babc3a51a4e6151085c54ae27523cb03b9d30867", ("ports/ffmpeg", "core/runtime", "core/std")),
    "mov-dispatcher": ("babc3a51a4e6151085c54ae27523cb03b9d30867", ("ports/ffmpeg", "core/runtime", "core/std")),
    "mov-sdk": ("babc3a51a4e6151085c54ae27523cb03b9d30867", ("ports/ffmpeg", "core/std")),
    "issuer-image2": ("0316e1041591dc4266f245edd2f4c2fdbb62d839", ("core",)),
    "issuer-imagepipe": ("fd05c7283371be8517069ae27eac08c61c495a6d", ("core",)),
    "issuer-mov": ("e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7", ("core",)),
}
IMAGE2_TOOLS = ("ports/ffmpeg/upstream/media_build.py", "ports/ffmpeg/upstream/img2dec-local-close.patch",
                "ports/ffmpeg/results/io/image2/check.py", "ports/ffmpeg/results/io/image2/probe.c")


def extract(repo, revision, paths, dest):
    with tempfile.TemporaryDirectory(dir=dest.parent) as temporary, tempfile.TemporaryFile() as tar:
        history = repo
        if subprocess.run(["git", "-C", repo, "cat-file", "-e", revision + "^{commit}"],
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            # A shallow public checkout can fetch its pinned ancestors without modifying the caller's Git state.
            history = Path(temporary) / "history.git"
            remote = subprocess.check_output(["git", "-C", repo, "remote", "get-url", "origin"], text=True).strip()
            subprocess.run(["git", "init", "--bare", "--quiet", history], check=True)
            subprocess.run(["git", "-C", history, "fetch", "--quiet", "--no-tags", "--depth=1", remote, revision], check=True)
        subprocess.run(["git", "-C", history, "archive", revision, *paths], stdout=tar, check=True)
        tar.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", dest], stdin=tar, check=True)


def stage(role, repo, cache):
    dest = cache / "sources" / role
    if (dest / ".ready").exists():
        return dest
    dest.mkdir(parents=True, exist_ok=True)
    revision, paths = ROLES[role]
    extract(repo, revision, paths, dest)
    if role == "image2":
        extract(repo, "9f8569c52e214c518ebb5dfa51e6d308f90167ee", IMAGE2_TOOLS, dest)
    if role == "mov-dispatcher":
        extract(repo, "088506924bb73425656df8c89c4ea84f1f79342d", ("ports/ffmpeg/bsf/movsub.vive",), dest)
    if role == "mov-sdk":
        for revision, files in json.loads((HERE / "mov-sdk-sources.json").read_text()).items():
            extract(repo, revision, files, dest)
        extract(repo, ROLES["issuer-mov"][0], ("core/runtime",), dest)
    patch = HERE / (role + ".patch")
    if patch.is_file():
        env = os.environ | {"GIT_CEILING_DIRECTORIES": str(dest.parent)}
        subprocess.run(["git", "apply", patch], cwd=dest, env=env, check=True)
    (dest / ".ready").write_text(revision + "\n")
    return dest


def issuer_name(profile):
    return "issuer-mov" if profile.startswith("mov-") else "issuer-" + profile


def archive_for(args):
    if args.archive:
        return args.archive.resolve()
    name = args.cache / "n8.1.1.tar.gz"
    if not name.exists():
        urllib.request.urlretrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + UPSTREAM, name)
    return name


def build(profile, args):
    cache = args.cache.resolve()
    project = stage(profile, args.repo, cache)
    core = stage(issuer_name(profile), args.repo, cache) / "core"
    media = stage("mov-sdk", args.repo, cache) if profile == "mov-dispatcher" else None
    if args.stage_only:
        return project
    native = args.native_c.resolve() if args.native_c else core / ".lake/build/bin/nativeC"
    if not args.native_c and not native.exists():
        subprocess.run(["lake", "build", "nativeC"], cwd=core, check=True)
    port = project / "ports/ffmpeg"
    builds = cache / "products" / profile
    builds.mkdir(parents=True, exist_ok=True)
    if profile == "image2":
        subprocess.run([sys.executable, port / "upstream/media_build.py", "--profile", "builtin",
                        "--mode", "both", "--archive", archive_for(args), "--native-c", native,
                        "--out", builds, "--cc", args.cc, "--jobs", str(args.jobs)], check=True)
        if not (builds / "checked").exists():
            (builds / "checked").symlink_to(builds / "vive")
        build_hybrid(builds / "vive", builds / "src-stock", builds / "prior", args.jobs)
    elif profile == "imagepipe":
        for arm in ("stock", "vive"):
            subprocess.run([sys.executable, port / "imagepipe/build.py", arm, "--out", builds,
                            "--archive", archive_for(args), "--core", core, "--native", native,
                            "--cc", args.cc, "-j", str(args.jobs)], check=True)
        imagepipe_portability(port, core, builds, args.cc, native)
    elif profile == "mov-helper":
        subprocess.run([sys.executable, port / "mov/build.py", "--out", builds, "--native-c", native,
                        "--runtime", core / "runtime"], env=os.environ | {"CC": args.cc}, check=True)
    else:
        sdk = args.ffmpeg_build.resolve() if args.ffmpeg_build else mov_sdk(args, media, native)
        for arm, flags in (("native", []), ("linked", ["--ffmpeg-build", sdk, "--parallel-recode"])):
            subprocess.run([sys.executable, port / "build.py", "--out", builds / arm,
                            "--native-c", native, "--cc", args.cc, *flags], check=True)
    (builds / "build.json").write_text(json.dumps({"profile": profile, "compiler": str(native),
        "host_cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]}, indent=2) + "\n")
    return builds


def imagepipe_portability(port, core, builds, cc, native):
    path = port / "imagepipe/build.py"
    spec = importlib.util.spec_from_file_location("historical_imagepipe", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    for profile, flags in (("normal", ()), ("checked", ("-fsanitize=address,undefined", "-fno-sanitize-recover=all"))):
        module.library(builds / "portability" / profile, core, cc, native=native, flags=flags)


def mov_sdk(args, project, native):
    root = args.cache.resolve() / "products/mov-sdk"
    if not (root / "build.json").exists():
        subprocess.run([sys.executable, project / "ports/ffmpeg/upstream/media_build.py", "--mode", "vive",
                        "--profile", "checked", "--archive", archive_for(args), "--native-c", native,
                        "--out", root, "--cc", args.cc, "--jobs", str(args.jobs),
                        "--vive-revision", "127e50ccb34c74efd6cb1a29c4f5945ac1faf27b", "--report", root / "build.json"],
                       check=True)
    return root / "vive"


def builtin_ffmpeg(args):
    root = args.cache.resolve() / "products/upstream-builtin"
    source, sdk = root / "source", root / "sdk"
    if not (sdk / "ffprobe_g").is_file():
        source.mkdir(parents=True, exist_ok=True)
        sdk.mkdir(parents=True, exist_ok=True)
        subprocess.run(["tar", "-xf", archive_for(args), "--strip-components=1", "-C", source], check=True)
        env = os.environ | {"GIT_CEILING_DIRECTORIES": str(root)}
        subprocess.run([source / "configure", "--disable-autodetect", "--disable-doc", "--disable-debug",
                        "--disable-ffplay", "--cc=" + args.cc, "--enable-version3", "--enable-zlib"],
                       cwd=sdk, env=env, check=True)
        subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg", "ffprobe"], cwd=sdk, env=env, check=True)
    return sdk


def arguments():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile", choices=("image2", "imagepipe", "mov-helper", "mov-dispatcher"))
    p.add_argument("--repo", type=Path, default=REPO)
    p.add_argument("--cache", type=Path, default=CACHE)
    p.add_argument("--archive", type=Path, help="FFmpeg n8.1.1 codeload archive")
    p.add_argument("--native-c", type=Path, help="prebuilt nativeC at the named historical issuer")
    p.add_argument("--ffmpeg-build", type=Path, help="prepared FFmpeg archive SDK for the linked MOV dispatcher")
    p.add_argument("--cc", default="cc" if sys.platform == "darwin" else "clang")
    p.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1))
    p.add_argument("--stage-only", action="store_true")
    return p


if __name__ == "__main__":
    args = arguments().parse_args()
    print(build(args.profile, args))
