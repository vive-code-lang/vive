"""Compare the registered libavcodec header APIs with FFmpeg's original implementation."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from ports.ffmpeg.mpaudio.check import link_flags
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command


def check(stock, checked, cc):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        unit = 'libavcodec/mpegaudiodecheader.o'
        command, _ = compile_command(stock, unit[:-2] + '.c')
        control = work / 'stock.o'
        command[command.index('-o') + 1] = control
        if '-MF' in command:
            command[command.index('-MF') + 1] = work / 'stock.d'
        subprocess.run([*command, '-Davpriv_mpegaudio_decode_header=stock_fields',
                        '-Dff_mpa_decode_header=stock_values'], cwd=stock, check=True)
        imports = subprocess.check_output(['nm', '-u', checked / unit], text=True).split()
        assert 'vive_mpa_header_fields' in {name.lstrip('_') for name in imports}
        link = checked.parent / 'link'
        lib = [stock / n / (n + '.a') for n in ('libavcodec', 'libavutil')]
        exe = work / 'headers'
        subprocess.run([cc, '-std=c11', '-O2', '-I', stock, '-I', stock / 'src',
                        HERE / 'check.c', control, checked / unit, link / 'libvive_mpaudio.a',
                        *lib, *link_flags(stock), '-o', exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--checked', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.cc)
