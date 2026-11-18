"""Compare the registered JPEG-LS entropy workers to the original encoder."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avclient import client_link


def check(stock, link, work):
    work.mkdir(parents=True, exist_ok=True)
    for bits in (32, 64):
        output = work / f'encoder-entropy-{bits}'
        cmd = client_link(stock)
        cmd[cmd.index('ffprobe_g')] = str(output)
        cmd[1:1] = ['-O2', '-DHAVE_AV_CONFIG_H', '-DBUILDING_avcodec',
                    f'-DJLS_64BIT_CACHE={int(bits == 64)}', '-I.', '-Isrc',
                    f'-I{link}', f'-I{HERE}', HERE / 'check.c', link / 'libvive_jpegls_encode.a']
        subprocess.run(cmd, cwd=stock, check=True)
        subprocess.run([output], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('stock', 'link', 'work'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.work.resolve())
