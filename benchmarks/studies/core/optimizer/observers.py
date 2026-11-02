"""Collect the Linux scheduling and guest-instruction observations shared by Core studies."""
from pathlib import Path
import subprocess

from benchmarks.studies.core.optimizer.instructions import guest_instructions


def busy_ticks(cpu):
    if cpu is None:
        return 0
    row = next(r.split() for r in Path('/proc/stat').read_text().splitlines()
               if r.startswith(f'cpu{cpu} '))
    return sum(int(row[i]) for i in (1, 2, 3, 6, 7, 8))


def marked_ir(command, symbol, path, valgrind):
    options = [valgrind, '--quiet', '--tool=callgrind', '--collect-atstart=no',
               '--toggle-collect='+symbol, '--cache-sim=no', '--branch-sim=no',
               '--callgrind-out-file='+str(path)]
    output = subprocess.check_output([*options, *command], text=True)
    instructions = guest_instructions(path)
    if instructions <= 0:
        raise ValueError(f'Callgrind recorded no instructions inside {symbol}')
    return output, instructions
