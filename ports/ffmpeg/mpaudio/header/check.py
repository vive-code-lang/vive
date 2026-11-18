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


def check(stock, checked, cc, debug=False):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        units = (
            ('mpegaudiodecheader', 'vive_mpa_header_fields',
             ('-Davpriv_mpegaudio_decode_header=stock_fields', '-Dff_mpa_decode_header=stock_values')),
            ('mpegaudio', 'vive_mpa_alloc_select_kbps', ('-Dff_mpa_l2_select_table=stock_alloc_table',)),
        )
        objects = []
        for name, root, names in units:
            stem = 'libavcodec/' + name
            command, _ = compile_command(stock, stem + '.c')
            control = work / (name + '.o')
            command[command.index('-o') + 1] = control
            if '-MF' in command:
                command[command.index('-MF') + 1] = control.with_suffix('.d')
            options = ['-DDEBUG'] if debug else []
            subprocess.run([*command, *names, *options], cwd=stock, check=True)
            replacement = checked / (stem + '.o')
            if debug:
                actual, _ = compile_command(checked, stem + '.c')
                replacement = work / (name + '-checked.o')
                actual[actual.index('-o') + 1] = replacement
                if '-MF' in actual:
                    actual[actual.index('-MF') + 1] = replacement.with_suffix('.d')
                subprocess.run([*actual, *options], cwd=checked, check=True)
            imports = subprocess.check_output(['nm', '-u', replacement], text=True).split()
            assert root in {symbol.lstrip('_') for symbol in imports}
            objects.extend((control, replacement))
        link = checked.parent / 'link'
        lib = [stock / n / (n + '.a') for n in ('libavcodec', 'libavutil')]
        exe = work / 'headers'
        subprocess.run([cc, '-std=c11', '-O2', '-I', stock, '-I', stock / 'src',
                        HERE / 'check.c', *objects, link / 'libvive_mpaudio.a',
                        *lib, *link_flags(stock), '-o', exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--checked', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    parser.add_argument('--debug', action='store_true', help='compare FFmpeg DEBUG log callback sequences')
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.cc, args.debug)
