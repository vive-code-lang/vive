"""Check native stream bounds, actual input ownership and single-sink admission.

Use a full linked Vive --app-build, its pinned --ffmpeg-build and a small Matroska --input.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT / 'upstream'))
from avclient import client_link


def check(app_build, ffmpeg, source, sanitize, host_source):
    link = client_link(ffmpeg)
    flags = ['-std=c11', '-O2', '-I', str(host_source), '-I', str(ffmpeg), '-I', str((ffmpeg / 'src').resolve())]
    if sanitize:
        flags += ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']
    host = [PORT/'recode/native_check.c', *(host_source/name for name in
            ('encode/host.c', 'transcode/host.c', 'media_io.c', 'recode/host.c'))]
    objects = [app_build / (name + '.o') for name in ('encode_mpeg4', 'range_luma', 'range_chroma', 'recode_mpeg4')]
    objects += list(app_build.glob("libvive_media_io.a"))
    with TemporaryDirectory(prefix='vive-recode-native-') as tmp:
        tmp = Path(tmp)
        exe = tmp/'probe'
        data = source.read_bytes()
        i = link.index('ffprobe_g')
        link[i:i+1] = [exe, *flags, *host, *objects]
        subprocess.run(link, cwd=ffmpeg, check=True)
        reports = {}
        for mode in ('count', 'max', 'order', 'reverse', 'retry', 'reset', 'retained'):
            case = tmp/mode
            case.mkdir()
            media, output, replacement = (case/name for name in ('input.mkv','output.mkv','replacement.mkv'))
            if mode != 'retry': shutil.copyfile(source, media)
            if mode == 'retained':
                os.link(media, output)
                replacement.write_bytes(data + b'new inode')
            elif mode == 'retry':
                shutil.copyfile(source, replacement)
            r = subprocess.run([exe, mode, media, output, replacement], capture_output=True, text=True, timeout=15)
            assert not r.returncode, (mode, r.stdout, r.stderr)
            assert 'runtime error:' not in r.stderr and 'ERROR: AddressSanitizer' not in r.stderr
            if mode in ('count', 'max'):
                assert 'encoder stream: Stream not found' in r.stderr and 'out=49aa14f1703de55e' in r.stdout
            if mode == 'order': assert output.read_bytes() == b'held'
            if mode == 'retained':
                assert output.read_bytes() == data and media.read_bytes() == data + b'new inode'
                assert media.stat().st_ino != output.stat().st_ino
            else:
                assert media.read_bytes() == data, mode
            reports[mode] = {'exit': r.returncode, 'stdout': r.stdout.strip(), 'stderr': r.stderr.strip()}
        return reports


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('app-build', 'ffmpeg-build', 'input'):
        parser.add_argument('--'+arg, type=Path, required=True)
    parser.add_argument('--host-source', type=Path, default=PORT, help='ports/ffmpeg tree used for the app build')
    parser.add_argument('--sanitize', action='store_true')
    args = parser.parse_args()
    print(json.dumps(check(args.app_build.resolve(), args.ffmpeg_build.resolve(), args.input.resolve(),
                           args.sanitize, args.host_source.resolve()), indent=2))
