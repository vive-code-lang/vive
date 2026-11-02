"""Configure the original FFmpeg callers with the retained caller-local checked headers."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FIXTURES = HERE / "fixtures"
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import issuer_lock

INPUTS = json.loads((FIXTURES / "inputs.json").read_text())


def hint(code, symbol):
    ordinary = "static inline bool " + symbol + "("
    return code.replace(ordinary, "static inline __attribute__((always_inline)) bool " + symbol + "(")


def headers(cache, package, placement):
    target = cache / "headers" / package / placement
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                tree = Path(temporary) / "link"
                source = FIXTURES / package if package == "db" else FIXTURES / package / "link"
                shutil.copytree(source, tree)
                checked, = tree.rglob("checked.h")
                code = checked.read_text()
                if package == "contexts":
                    if placement in ("root", "both"):
                        code = hint(code, "vv_local_16_vive_jls_regular_p_0")
                    if placement in ("wrapper", "both"):
                        code = hint(code, "vive_jls_regular")
                elif placement != "default":
                    code = hint(code, f"vv_local_{len(placement)}_{placement}_p_0")
                checked.write_text(code)
                tree.rename(target)
    return target


def provider(link, subject):
    """Expose the original checked entry bodies for FFmpeg's configure-time link test."""
    archive = link / ("libvive_" + subject["registration"] + ".a")
    if not archive.is_file():
        checked, = link.rglob("checked.h")
        host, = link.glob("*_vive.h")
        prologue = '#define VIVE_FFMPEG_HOST_PROTOTYPES_ONLY 1\n#include "' + host.name + '"\n'
        objects = []
        for entry in subject["roots"]:
            unit = link / (entry + ".c")
            source = checked.read_text().replace("static inline bool " + entry + "(", "bool " + entry + "(")
            unit.write_text(prologue + source)
            obj = unit.with_suffix(".o")
            subprocess.run(["clang-18", "-std=c11", "-O2", "-fPIC", "-I", link, "-I", checked.parent,
                            "-c", unit, "-o", obj], check=True)
            objects.append(obj)
        subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def upstream(cache, supplied_archive):
    target = cache / ("ffmpeg-source-" + INPUTS["upstream"])
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                stage = Path(temporary)
                archive = supplied_archive
                if not archive:
                    archive = stage / "source.tar.gz"
                    urllib.request.urlretrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + INPUTS["upstream"], archive)
                subprocess.run(["tar", "-xf", archive, "-C", stage], check=True)
                next(p for p in stage.iterdir() if p.is_dir()).rename(target)
    return target


def sdk(cache, package, placement, supplied_archive, programs=False, jobs=8):
    target = cache / "sdk" / (package + "-" + placement)
    stock = package == "stock"
    subject = INPUTS["subjects"]["contexts" if stock else package]
    with issuer_lock(target):
        source = cache / "sources" / package
        with issuer_lock(source):
            if not source.is_dir():
                pristine = upstream(cache, supplied_archive)
                with tempfile.TemporaryDirectory(dir=source.parent) as temporary:
                    tree = Path(temporary) / "source"
                    shutil.copytree(pristine, tree, symlinks=True)
                    if not stock:
                        subprocess.run(["git", "apply", FIXTURES / package / "ffmpeg.patch"], cwd=tree,
                                       env={**os.environ, "GIT_CEILING_DIRECTORIES": str(tree.parent)}, check=True)
                    tree.rename(source)
        target.mkdir(exist_ok=True)
        if not (target / "ffbuild/config.mak").is_file():
            flags = [*INPUTS["common"], *subject["components"], "--cc=clang-18"]
            if not stock:
                link = headers(cache, package, placement)
                provider(link, subject)
                flags += ["--enable-version3", "--enable-libvive-" + subject["registration"].replace("_", "-"),
                          "--extra-cflags=-I" + str(link), "--extra-ldflags=-L" + str(link)]
            with (target / "configure.log").open("w") as log:
                subprocess.run([source / "configure", *flags], cwd=target, stdout=log,
                               stderr=subprocess.STDOUT, check=True)
        if programs and not all((target / p).is_file() for p in ("ffmpeg", "ffprobe")):
            with (target / "build.log").open("w") as log:
                subprocess.run(["make", "-j" + str(jobs), "ffmpeg", "ffprobe"], cwd=target, stdout=log,
                               stderr=subprocess.STDOUT, check=True)
    return target
