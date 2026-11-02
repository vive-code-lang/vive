"""Run the registered GIF remux for one movie or the original five-command cohort."""
from pathlib import Path
import json
import struct
import subprocess
import sys
from time import perf_counter_ns


def main():
    exe, route, destination, mode, *names = sys.argv[1:]
    target = Path(destination)
    inputs = [(Path(name), Path(name).read_bytes() if route == 'pipe' else None) for name in names]
    total = 0
    start = perf_counter_ns()
    for path, data in inputs:
        command = [exe, '-nostdin', '-y', '-v', 'error', '-threads', '1', '-ignore_loop', '1',
                   '-f', 'gif', '-i', 'pipe:0' if data is not None else path, '-map', '0:v:0', '-c:v', 'copy',
                   '-fflags', '+bitexact', '-loop', '0', '-final_delay', '-1', '-f', 'gif',
                   'pipe:1' if route == 'pipe' else target]
        output = subprocess.check_output(command, input=data)
        size = len(output) if route == 'pipe' else target.stat().st_size
        total += size
        if mode == 'capture':
            sys.stdout.buffer.write(struct.pack('<I', size)+(output if route == 'pipe' else target.read_bytes()))
    elapsed = perf_counter_ns()-start
    if mode == 'time':
        print(json.dumps({'operation_ns': elapsed, 'commands': len(inputs), 'muxed_bytes': total}))


if __name__ == '__main__':
    main()
