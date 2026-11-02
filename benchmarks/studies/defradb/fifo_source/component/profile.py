"""Count guest instructions in the four width-65 scan bodies of the measured ELF."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import time
from measure import ARMS, digest


def profile(exe, out):
    out.mkdir()
    with (out / 'children.jsonl').open('x') as log:
        for arm in ARMS:
            fn = {'cpp': 'cpp_window', 'rust': '*cursor_window_component*rust_window*'}.get(
                arm, '*cursor_window_component*vive_window*')
            target = out / (arm + '.callgrind')
            cmd = ['valgrind', '--tool=callgrind', '--collect-atstart=no', '--toggle-collect=' + fn,
                   '--cache-sim=no', '--branch-sim=no', '--callgrind-out-file=' + str(target),
                   str(exe), arm, '4096', '65', '1']
            start = time.time_ns()
            child = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            affinity = sorted(os.sched_getaffinity(child.pid))
            stdout, stderr = child.communicate()
            print(json.dumps(dict(arm=arm, argv=cmd, pid=child.pid, affinity=affinity, start_ns=start,
                                  end_ns=time.time_ns(), status=child.returncode, stdout=stdout, stderr=stderr)),
                  file=log, flush=True)
            assert child.returncode == 0 and int(stdout.split()[1]) == digest(4096, 65), (arm, stdout, stderr)
            total = next(int(s.split()[1]) for s in target.read_text().splitlines() if s.startswith('summary:'))
            assert total > 0, (arm, fn)
            print(arm, total, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    profile(args.exe, args.out)
