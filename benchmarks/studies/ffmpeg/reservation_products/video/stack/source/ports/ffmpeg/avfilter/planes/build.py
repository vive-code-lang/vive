"""Install FFmpeg's plane projections and a package-local export of checked standard row bounds."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROWS=HERE.parents[3]/'core/std/strided_range.vive'

def rows_object(out,native,cc,runtime,flags,role):
    for header in ('vive_filter_planes.h', 'vive_filter_view.h'):
        shutil.copyfile(HERE/header, out/header)
    source=out/(role+'_rows_within.c');obj=source.with_suffix('.o')
    with source.open('wb') as f:
        subprocess.run([native,'export',ROWS,'byte_rows_within','vive_'+role+'_rows_within'],check=True,stdout=f)
    subprocess.run([cc,'-std=c11','-O2','-fPIC',*flags,'-I',runtime,'-c',source,'-o',obj],check=True)
    return obj


def build_filter(package, roles, option, library, flags, description):
    from avfilter.copy.build import SAN, patch, prepare

    p = argparse.ArgumentParser(description=description)
    for name in ("archive", "out", "native-c"):
        p.add_argument("--" + name, required=True, type=Path)
    p.add_argument("--mode", choices=("stock", "vive"), required=True)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--vulkan-headers", type=Path)
    p.add_argument("-j", type=int, default=2)
    a = p.parse_args()
    root = a.out.resolve()
    source, product = root / ("src-" + a.mode), root / a.mode
    product.mkdir(parents=True, exist_ok=True)
    prepare(source, a.archive.resolve())
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(root)}
    flags = [*flags, "--enable-filter=" + ",".join(roles), "--cc=" + a.cc]
    cflags, ldflags = (SAN.copy(), SAN.copy()) if a.sanitize else ([], [])
    if a.vulkan_headers:
        flags.append("--enable-vulkan")
        cflags.append("-I" + str(a.vulkan_headers.resolve()))
    if a.mode == "vive":
        patch(source, package / "ffmpeg.patch", env)
        provider = root / "provider"
        library(provider, a.native_c.resolve(), a.cc, flags=cflags)
        flags.append("--enable-" + option)
        cflags.append("-I" + str(provider))
        ldflags.append("-L" + str(provider))
    if cflags:
        flags.append("--extra-cflags=" + " ".join(cflags))
    if ldflags:
        flags.append("--extra-ldflags=" + " ".join(ldflags))
    subprocess.run([source / "configure", *flags], cwd=product, env=env, check=True)
    subprocess.run(["make", "-j" + str(a.j), "ffmpeg", "ffprobe", "libavfilter/tests/filtfmts"],
                   cwd=product, env=env, check=True)
