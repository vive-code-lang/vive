"""Run stock and checked FFmpeg inside the Android VM with Java and NDK MediaCodec."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from android_fixture import cli_library, instrumentation_apk, run

PACKAGE = 'org.vive.ffmpeg.mediacodec'


def packets(raw, checksums):
    offset, rows = 0, []
    for line in checksums.decode().splitlines():
        if line.startswith('#') or not line:
            continue
        fields = [s.strip() for s in line.split(',')]
        count = int(fields[4])
        payload = raw[offset:offset + count]
        assert hashlib.md5(payload).hexdigest() == fields[5], line
        rows.append((fields[:4], payload, fields[6:]))
        offset += count
    assert offset == len(raw) and rows
    return rows


def compare_packets(original, checked):
    assert len(original) == len(checked) == 6
    for (metadata, data, _), (new_metadata, payload, side) in zip(original, checked):
        assert metadata == new_metadata
        if side:
            assert side[0] == 'S=1' and len(side) == 3
            count = int(side[1]); extra = data[:count]
            assert hashlib.md5(extra).hexdigest() == side[2]
            # MediaCodec's VP9 configuration uses WebM CodecPrivate TLVs.
            at = 0
            while at < len(extra):
                assert at + 2 <= len(extra)
                at += 2 + extra[at + 1]
            assert at == len(extra)
            assert data[count:] == payload
        else:
            assert data == payload


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path)
    parser.add_argument('checked', type=Path)
    parser.add_argument('sample', type=Path, help='known eight-bit VP9 IVF or WebM input')
    for flag in ('sdk', 'ndk', 'jdk'):
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--serial', required=True)
    parser.add_argument('--platform', default='android-35')
    parser.add_argument('--build-tools', default='35.0.0')
    args = parser.parse_args()
    adb = [args.sdk / 'platform-tools/adb', '-s', args.serial]
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        bins = next((args.ndk / 'toolchains/llvm/prebuilt').glob('*/bin'))
        libs = [cli_library(getattr(args, mode).resolve(), mode, work, bins, HERE / 'fixture/cli.c',
                            ('-Wl,--wrap=android_binder_threadpool_init_if_required',)) for mode in ('stock', 'checked')]
        apk = instrumentation_apk(work, HERE / 'fixture', libs, args.sdk, args.jdk, args.platform, args.build_tools)
        run(*adb, 'install', '-r', apk)
        try:
            def invoke(mode, flags, media, require=True):
                dest = shlex.join(['run-as', PACKAGE, 'sh', '-c', 'mkdir -p files && cat > files/input'])
                subprocess.run([*adb, 'shell', '-T', dest], input=media, stdout=subprocess.DEVNULL, check=True)
                options = ['ffmpeg', '-nostdin', '-hide_banner', '-loglevel', 'error', '-y', *map(str, flags), '@output']
                argv = base64.b64encode(json.dumps(options).encode()).decode()
                receipt = run(*adb, 'shell', 'am', 'instrument', '-w', '-e', 'mode', mode, '-e', 'argv', argv, PACKAGE + '/.Probe')
                status = re.search(r'INSTRUMENTATION_RESULT: cli=(-?\d+)', receipt)
                if not status or int(status[1]):
                    if require:
                        raise RuntimeError(f'{mode} {flags}: {receipt}')
                    return None
                return subprocess.check_output([*adb, 'exec-out', 'run-as', PACKAGE, 'cat', 'files/output'])

            raw = bytes((i * 13 + (i // 96) * 23) & 255 for i in range(96 * 64 * 3 // 2 * 6))
            sampled = args.sample.read_bytes()
            for ndk in ('0', '1'):
                encoder = ['-f', 'rawvideo', '-video_size', '96x64', '-pixel_format', 'nv12', '-framerate', '25',
                           '-i', '@input', '-c:v', 'vp9_mediacodec', '-ndk_codec', ndk, '-ndk_async', '0',
                           '-g', '6', '-b:v', '256k', '-profile:v', 'profile0']
                modes = ('stock', 'checked')
                encoded = [packets(invoke(mode, [*encoder, '-f', 'rawvideo'], raw),
                                   invoke(mode, [*encoder, '-f', 'framemd5'], raw)) for mode in modes]
                compare_packets(*encoded)
                side = sum(bool(row[2]) for row in encoded[1])
                print(f'ndk_codec={ndk}: six encoded packet payloads and timestamps matched; {side} VP9 configuration records', flush=True)
                dec = ['-c:v', 'vp9_mediacodec', '-ndk_codec', ndk, '-i', '@input', '-c:v', 'rawvideo', '-f', 'framemd5']
                expected = invoke('stock', ['-c:v', 'vp9', '-i', '@input', '-c:v', 'rawvideo', '-f', 'framemd5'], sampled)
                actual = invoke('checked', dec, sampled, False)
                if actual is None:
                    if invoke('stock', dec, sampled, False) is not None:
                        raise AssertionError('Only the checked device refused this stream')
                    print(f'ndk_codec={ndk}: device decoder unavailable for both implementations', flush=True)
                else:
                    assert actual == expected, 'decoded frame data or timestamps differ from the software decoder'
                    print(f'ndk_codec={ndk}: {sum(x.startswith(b"0,") for x in actual.splitlines())} decoded frames match software', flush=True)
        finally:
            run(*adb, 'uninstall', PACKAGE)


if __name__ == '__main__':
    main()
