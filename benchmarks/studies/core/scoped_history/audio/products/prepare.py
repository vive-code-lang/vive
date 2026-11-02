"""Prepare the pinned FFmpeg SDK and the three historical Core compilers."""
import argparse
import sys
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from scoped_audio import HERE, PINS, ROOT, git_export, run
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch, compiler_cache


def ffmpeg_sdk(work, source=None, jobs=4):
    sdk = work / "ffmpeg-sdk"
    src = Path(source).resolve() if source else work / "ffmpeg"
    if not source and not src.exists():
        run(["git", "clone", "--depth=1", "--branch", "n8.1.1", "https://github.com/FFmpeg/FFmpeg.git", src])
        if run(["git", "rev-parse", "HEAD"], cwd=src).strip() != PINS["ffmpeg"]:
            raise ValueError("FFmpeg checkout differs from the original n8.1.1 revision")
    libraries = ["libswresample/libswresample.a", "libavutil/libavutil.a"]
    if not all((sdk / path).is_file() for path in libraries):
        sdk.mkdir(parents=True, exist_ok=True)
        run([
            src / "configure", "--disable-everything", "--disable-programs", "--disable-doc",
            "--disable-debug", "--disable-network", "--enable-static", "--disable-shared",
            "--enable-swresample", "--cc=clang", "--cxx=clang++",
        ], cwd=sdk)
        run(["make", "-j" + str(jobs), *libraries], cwd=sdk)
    return sdk, src


DEFAULT_COMPILERS = Path(tempfile.gettempdir()) / "vive-scoped-audio-issuers"


def compiler_root(work, base_source=None):
    return compiler_cache(work, 'affine-audio', ('pre-affine', 'affine', 'select-store'), base_source)


def historical_compilers(work=DEFAULT_COMPILERS, jobs=4, base_source=None):
    names = ("pre-affine", "affine", "select-store")
    work = compiler_root(work, base_source)
    work.mkdir(parents=True, exist_ok=True)
    binaries = {name: work / name / "nativeC" for name in names}
    if all(binary.is_file() and (binary.parent / "runtime/values.h").is_file() for binary in binaries.values()):
        return binaries

    with tempfile.TemporaryDirectory(prefix="core-", dir=work) as temporary:
        checkout = Path(temporary)
        if base_source:
            shutil.copytree(Path(base_source) / "core", checkout / "core")
        else:
            revision = PINS["public_compiler_base"]
            paths = run(["git", "ls-tree", "-r", "--name-only", revision, "core"], cwd=ROOT)
            files = [
                path for path in paths.splitlines()
                if path.endswith(".lean") or path.startswith(("core/runtime/", "core/std/"))
                or Path(path).name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
            ]
            git_export(revision, files, checkout)
        for name in names:
            patch = lzma.decompress((HERE / "historical" / (name + ".patch.xz")).read_bytes())
            apply_patch(checkout, patch)
            binary = binaries[name]
            binary.parent.mkdir(exist_ok=True)
            if not binary.is_file():
                run(["lake", "build", "nativeC"], cwd=checkout / "core",
                    env=os.environ | {"LEAN_NUM_THREADS": str(jobs)})
                shutil.copy2(checkout / "core/.lake/build/bin/nativeC", binary)
            shutil.copytree(checkout / "core/runtime", binary.parent / "runtime", dirs_exist_ok=True)
    return binaries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("ffmpeg", "compilers"))
    parser.add_argument("--source", type=Path, help="existing pinned FFmpeg source tree")
    parser.add_argument("--base-source", type=Path, help="Git export of the public compiler base")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path, default=Path(tempfile.gettempdir()) / "vive-scoped-products")
    args = parser.parse_args()
    work = args.out.resolve()
    work.mkdir(parents=True, exist_ok=True)
    if args.kind == "ffmpeg":
        print(ffmpeg_sdk(work, args.source, args.jobs)[0])
    else:
        print(historical_compilers(work, args.jobs, args.base_source))


if __name__ == "__main__":
    main()
