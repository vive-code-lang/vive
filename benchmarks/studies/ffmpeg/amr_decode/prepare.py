"""Prepare stock, separately linked and in-caller registered AMR products from FFmpeg 8.1.1."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PORT = ROOT / 'ports/ffmpeg'
ARMS = ('stock', 'external', 'embedded')


def source_revision(root):
    marker = root / 'revision'
    if marker.is_file():
        return marker.read_text().strip()
    result = subprocess.run(['git', '-C', root, 'rev-parse', 'HEAD'], capture_output=True, text=True)
    return result.stdout.strip() if result.returncode == 0 else None


def link_client(build, source, cc, directory):
    from upstream.avclient import client_link
    obj = directory / 'amr-client.o'
    subprocess.run([cc, '-std=c11', '-O3', '-I', build, '-I', source, '-c', HERE / 'client.c',
                    '-o', obj], check=True)
    command = client_link(build)
    command[command.index('-o') + 1] = str(directory / 'amr-client')
    command.insert(1, str(obj))
    subprocess.run(command, cwd=build, check=True)


def build_arm(arm, source, target, core, native, cc, jobs, packages):
    from bsf.annexb_build import COMMON, check_registered_exports
    format_build, parser_build, decoder_build = packages
    start = monotonic()
    build = target / arm
    build.mkdir(parents=True, exist_ok=True)
    flags = [*COMMON, *format_build.FLAGS, *decoder_build.PCM_OUTPUTS, '--cc=' + cc]
    local = arm == 'embedded'
    if arm != 'stock':
        link = build / 'checked'
        for package in packages:
            package.library(link, core, native, cc, local_exports=local)
            flags.append('--enable-libvive-' + package.HERE.name.replace('_', '-'))
        flags.extend(['--extra-cflags=-I' + str(link), '--extra-ldflags=-L' + str(link)])
    subprocess.run([source / 'configure', *dict.fromkeys(flags)], cwd=build, check=True)
    subprocess.run(['make', '-j' + str(jobs), 'ffprobe', 'ffmpeg'], cwd=build, check=True)
    if arm != 'stock':
        check_registered_exports(build, 'amr_parser', parser_build.GROUPS, local)
        check_registered_exports(build, 'amrnbdec', {'reorder': decoder_build.UNPACK, **decoder_build.NB_MODULES}, local)
        check_registered_exports(build, 'amrwbdec', {'reorder': decoder_build.UNPACK, 'pitch': decoder_build.WB_PITCH}, local)
    link_client(build, source, cc, build)
    return {'arm': arm, 'seconds': monotonic() - start}


def attach_sdk(target, specification, cc):
    arm, path = specification.split('=', 1)
    build = Path(path).resolve()
    make_config = (build / 'ffbuild/config.mak').read_text().splitlines()
    source = next(line.split('=', 1)[1] for line in make_config if line.startswith('SRC_PATH='))
    directory = target / arm
    directory.mkdir(parents=True, exist_ok=True)
    link_client(build, (build / source).resolve(), cc, directory)
    exe = directory / 'ffmpeg'
    if not exe.exists():
        exe.symlink_to(build / 'ffmpeg')
    elif exe.resolve() != (build / 'ffmpeg').resolve():
        raise ValueError(f'{arm} already uses a different FFmpeg build in this cache')
    return {'arm': arm, 'build': str(build)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', type=Path, required=True)
    parser.add_argument('--archive', type=Path, help='pinned FFmpeg n8.1.1 Git codeload tar.gz')
    parser.add_argument('--sdk', action='append', default=[], metavar='ARM=BUILD',
                        help='attach a client to an existing FFmpeg build, including previous source arms')
    parser.add_argument('--ports', type=Path, default=PORT,
                        help='ports/ffmpeg from the requested public Vive source revision')
    parser.add_argument('--arm', action='append', choices=ARMS, help='build a single arm (repeatable)')
    parser.add_argument('--core', type=Path, default=ROOT / 'core')
    parser.add_argument('--native-c', type=Path, help='built Core nativeC (defaults to the supplied Core tree)')
    parser.add_argument('--cc', default='clang')
    parser.add_argument('-j', '--jobs', type=int, default=8, help='total parallel make jobs')
    args = parser.parse_args()
    start = monotonic()
    target = args.cache.resolve() / 'historical/amr-decode'
    target.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(args.ports.resolve()))
    if args.sdk:
        if args.archive or args.arm:
            parser.error('choose an archive build or existing SDKs')
        attached = [attach_sdk(target, spec, args.cc) for spec in args.sdk]
        receipt = {'sdk_products': attached, 'total_setup_seconds': monotonic() - start}
        (target / 'sdk-setup.json').write_text(json.dumps(receipt, indent=2) + '\n')
        print(json.dumps(receipt, indent=2))
        return
    if not args.archive:
        parser.error('supply the pinned FFmpeg --archive or one or more --sdk ARM=BUILD arguments')
    from upstream.build import PIN, prepare
    from amr import build as format_build
    from amr_parser import build as parser_build
    from amr_bits import build as decoder_build
    packages = (format_build, parser_build, decoder_build)
    arms = tuple(dict.fromkeys(args.arm or ARMS))
    core = args.core.resolve()
    native = args.native_c.resolve() if args.native_c else core / '.lake/build/bin/nativeC'
    stock, checked = target / 'src-stock', target / 'src-checked'
    for source in (stock, checked):
        prepare(source, args.archive.resolve())
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(target))
    for package in packages:
        patch = package.HERE / 'ffmpeg.patch'
        if subprocess.run(['git', 'apply', '--reverse', '--check', patch], cwd=checked, env=env,
                          capture_output=True).returncode:
            subprocess.run(['git', 'apply', patch], cwd=checked, env=env, check=True)
    ready = monotonic()
    workers = min(len(arms), max(1, args.jobs))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = [pool.submit(build_arm, arm, stock if arm == 'stock' else checked, target, core,
                            native, args.cc, max(1, args.jobs // workers), packages) for arm in arms]
        products = [job.result() for job in jobs]
    receipt = {'ffmpeg_version': '8.1.1', 'ffmpeg_revision': PIN, 'archive': args.archive.name, 'compiler': args.cc,
               'provider_revision': source_revision(args.ports.resolve().parents[1]),
               'core_source_revision': source_revision(core.parent), 'native_c': str(native),
               'packages': [package.HERE.name for package in packages], 'products': products,
               'source_setup_seconds': ready - start, 'total_setup_seconds': monotonic() - start}
    (target / 'setup.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
