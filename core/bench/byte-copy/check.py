"""Run the checked copy and scalar map on protected, unaligned host memory."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        bins = CORE / '.lake/build/bin'
        units = []
        for proc in ('byte_copy', 'scalar_copy', 'copy_adjacent'):
            unit = temp / (proc + '.c')
            unit.write_bytes(subprocess.check_output([bins/'nativeC', 'export', HERE/'copy.vive', proc, 'vive_'+proc]))
            units.append(unit)
        flags = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all'] if args.sanitize else []
        exe = temp/'test'
        subprocess.run([os.getenv('CC', 'cc'), '-O2', '-std=c11', *flags, '-I', CORE/'runtime', *units, HERE/'host.c', '-o', exe], check=True)
        subprocess.run([exe], check=True)
