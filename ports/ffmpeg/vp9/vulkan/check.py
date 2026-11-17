"""Compare registered VP9 Vulkan requests against the original SDK structures and callbacks."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.avclient import client_link
from vp9.vulkan.build import library


def check(source, build, headers, native, runtime, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    link = out / 'link'
    archive = library(link, native, cc, runtime)
    file = Path('libavcodec/vulkan_vp9.c')
    old = (source / file).read_text()
    private = old[old.index('typedef struct VP9VulkanDecodePicture'):old.index('static int vk_vp9_fill_pict')]
    (out / 'vp9_vk_private.h').write_text(private)
    overlay = out / 'source'
    (overlay / file.parent).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / file, overlay / file)
    subprocess.run(['git', 'apply', '--include=' + str(file), HERE / 'ffmpeg.patch'], cwd=overlay, check=True,
                   env=os.environ | {'GIT_CEILING_DIRECTORIES': str(out)})
    flags = [cc, '-std=c17', '-O2', '-DHAVE_AV_CONFIG_H', '-DBUILDING_avcodec',
             '-I', build, '-I', source, '-I', source / 'libavcodec', '-I', headers, '-I', link, '-I', out]
    original, checked = out / 'original.o', out / 'checked.o'
    subprocess.run([*flags, '-Dff_vk_dec_vp9_desc=stock_vk_vp9_desc', '-Dff_vp9_vulkan_hwaccel=stock_vp9_vulkan_hwaccel',
                    '-c', source / file, '-o', original], check=True)
    subprocess.run([*flags, '-DCONFIG_LIBVIVE_VP9_VULKAN=1', '-c', overlay / file, '-o', checked], check=True)
    opts = client_link(build)[1:]
    program = out / 'capture'
    opts[opts.index('-o') + 1] = program
    subprocess.run([*flags, HERE / 'check.c', original, checked, archive, *opts], cwd=build, check=True)
    subprocess.run([program], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source', 'build', 'headers', 'out'):
        parser.add_argument('--' + name, type=Path, required=True)
    core = PORT.parents[1] / 'core'
    parser.add_argument('--native', type=Path, default=core / '.lake/build/bin/nativeC')
    parser.add_argument('--runtime', type=Path, default=core / 'runtime')
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args = parser.parse_args()
    check(args.source.resolve(), args.build.resolve(), args.headers.resolve(), args.native.resolve(),
          args.runtime.resolve(), args.out.resolve(), args.cc)
