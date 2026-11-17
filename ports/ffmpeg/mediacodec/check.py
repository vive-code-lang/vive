"""Compare registered VP9 MediaCodec encoders and decoders on an Android device."""
import argparse
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock', type=Path)
    p.add_argument('checked', type=Path)
    p.add_argument('samples', nargs='+', type=Path)
    p.add_argument('--adb', default='adb')
    p.add_argument('--serial', required=True)
    args = p.parse_args()
    adb = [args.adb, '-s', args.serial]

    def shell(argv):
        return subprocess.run([*adb, 'shell', '-T', shlex.join(map(str, argv))], capture_output=True)

    def push(file, path):
        subprocess.run([*adb, 'push', file, path], stdout=subprocess.DEVNULL, check=True)

    temp = shell(['mktemp', '-d', '/data/local/tmp/vive-mediacodec.XXXXXX'])
    temp.check_returncode()
    remote = temp.stdout.decode().strip()
    try:
        for mode in ('stock', 'checked'):
            push(getattr(args, mode), remote + '/' + mode)

        def compare(label, options, required=True, split_config=False):
            runs = [shell([remote + '/' + mode, '-nostdin', '-hide_banner', '-loglevel', 'error', '-xerror', *options])
                    for mode in ('stock', 'checked')]
            if runs[0].returncode != runs[1].returncode or (not split_config and runs[0].stdout != runs[1].stdout):
                raise AssertionError(f'{label} differed: ' + str([(r.returncode, len(r.stdout)) for r in runs]))
            if required and runs[0].returncode:
                raise RuntimeError(f'{label}: {runs[0].stderr.decode(errors="replace")}')
            if split_config:
                print(f'{label}: stock {len(runs[0].stdout)} bytes, checked {len(runs[1].stdout)} bytes with CodecPrivate in side data', flush=True)
            else:
                print(f'{label}: exit {runs[0].returncode}, {len(runs[0].stdout)} matching bytes', flush=True)
            return runs[1].returncode, runs[1].stdout

        def decode(name):
            return ['-c:v', 'vp9_mediacodec', '-ndk_codec', '1', '-i', name,
                    '-c:v', 'rawvideo', '-f', 'framemd5', 'pipe:1']

        with tempfile.TemporaryDirectory() as scratch:
            raw = Path(scratch) / 'input.nv12'
            raw.write_bytes(bytes((i * 13 + (i // 96) * 23) & 255 for i in range(96 * 64 * 3 // 2 * 6)))
            push(raw, remote + '/input.nv12')
            for async_mode in (0, 1):
                encoder = ['-f', 'rawvideo', '-video_size', '96x64', '-pixel_format', 'nv12', '-framerate', '25',
                           '-i', remote + '/input.nv12', '-c:v', 'vp9_mediacodec', '-ndk_codec', '1',
                           '-ndk_async', str(async_mode), '-b:v', '256k', '-g', '6', '-profile:v', 'profile0']
                _, ivf = compare(f'NDK encode async={async_mode}', [*encoder, '-f', 'ivf', 'pipe:1'], split_config=True)
                assert ivf[:4] == b'DKIF' and ivf[8:12] == b'VP90' and len(ivf) > 44
                encoded = Path(scratch) / 'output.ivf'
                encoded.write_bytes(ivf)
                push(encoded, remote + '/output.ivf')
                device = decode(remote + '/output.ivf')
                software = ['-c:v', 'vp9', *device[4:]]
                control = shell([remote + '/stock', '-nostdin', '-v', 'error', '-xerror', *software])
                checked = shell([remote + '/checked', '-nostdin', '-v', 'error', '-xerror', *device])
                control.check_returncode()
                checked.check_returncode()
                assert checked.stdout == control.stdout and len(re.findall(b'^0,', checked.stdout, re.MULTILINE)) == 6
                print(f'NDK round trip async={async_mode}: all six frames matched the software decoder', flush=True)
            status, _ = compare('strict B-frame refusal', [*encoder, '-bf', '2', '-f', 'ivf', 'pipe:1'], False)
            assert status != 0
        accepted = 0
        for file in args.samples:
            destination = remote + '/sample' + file.suffix
            push(file, destination)
            device = decode(destination)
            stock, checked = [shell([remote + '/' + mode, '-nostdin', '-v', 'error', '-xerror', *device]) for mode in ('stock', 'checked')]
            # An upstream MediaCodec EAGAIN during drain can abort FFmpeg's CLI.
            # When that happens, the independent software decoder supplies the control.
            if stock.returncode == 134 and checked.returncode == 0:
                stock = shell([remote + '/stock', '-nostdin', '-v', 'error', '-xerror', '-c:v', 'vp9', *device[4:]])
            if checked.returncode == 0 and stock.returncode == 0:
                assert stock.stdout == checked.stdout, file.name
                rows = sum(row.startswith(b'0,') for row in checked.stdout.splitlines())
                accepted += bool(rows)
                print(f'{file.name}: {rows} matching frame records', flush=True)
            else:
                assert stock.returncode and checked.returncode, (file.name, stock.returncode, checked.returncode)
                print(f'{file.name}: stock exit {stock.returncode}, checked exit {checked.returncode}', flush=True)
        if not accepted:
            raise AssertionError('The device produced no frames for the supplied files')
        print(f'{accepted}/{len(args.samples)} input streams produced frames on {args.serial}')
    finally:
        shell(['rm', '-r', remote]).check_returncode()


if __name__ == '__main__':
    main()
