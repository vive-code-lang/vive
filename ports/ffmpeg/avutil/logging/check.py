"""Compare FFmpeg's public logger on pipes and terminals with the two configured builds."""
import argparse
import errno
import os
from pathlib import Path
import pty
import re
import subprocess
import sys
import tempfile
import termios

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.compare_client import transcript


def terminal(exe, color, tty):
    env = {k: v for k, v in os.environ.items() if not k.startswith("AV_LOG_FORCE_")}
    env.update(color, TZ="UTC")
    if tty:
        reader, writer = pty.openpty()
        flags = termios.tcgetattr(writer)
        flags[1] &= ~termios.OPOST
        termios.tcsetattr(writer, termios.TCSANOW, flags)
        with tempfile.TemporaryFile() as out:
            proc = subprocess.Popen([exe, "--terminal"], env=env, stderr=writer, stdout=out)
            os.close(writer)
            chunks = []
            try:
                while True:
                    try:
                        chunk = os.read(reader, 4096)
                    except OSError as error:
                        if error.errno != errno.EIO:
                            raise
                        break
                    if not chunk:
                        break
                    chunks.append(chunk)
            finally:
                os.close(reader)
            if proc.wait():
                raise subprocess.CalledProcessError(proc.returncode, proc.args)
            out.seek(0)
            return out.read(), b"".join(chunks)
    run = subprocess.run([exe, "--terminal"], env=env, capture_output=True, check=True)
    return run.stdout, run.stderr


def normalize(data, frozen):
    data = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ ADDRESS", data)
    if not frozen:
        data = re.sub(rb"\b\d{2}:\d{2}:\d{2}\.\d{3} ", b"TIME ", data)
        data = re.sub(rb"\b\d{4}-\d{2}-\d{2} TIME ", b"DATETIME ", data)
    return data


def compare_programs(stock, vive, *, frozen=False):
    modes = [
        {"TERM": ""}, {"TERM": "xterm"}, {"TERM": "xterm-256color"},
        {"AV_LOG_FORCE_COLOR": "", "TERM": "dumb"}, {"AV_LOG_FORCE_COLOR": "1", "AV_LOG_FORCE_256COLOR": "1"},
        {"AV_LOG_FORCE_COLOR": "1", "AV_LOG_FORCE_NOCOLOR": "0", "TERM": "xterm-256color"},
    ]
    total = 0
    for mode in modes:
        for tty in (False, True):
            left = terminal(stock, mode, tty)
            right = terminal(vive, mode, tty)
            if left[0] != right[0] or normalize(left[1], frozen) != normalize(right[1], frozen):
                raise ValueError((mode, tty, "terminal output differs"))
            total += len(left[1])
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    programs = [args.work.resolve() / ("logger-" + name) for name in ("stock", "vive")]
    outputs = [transcript(HERE/"check.c", build.resolve(), exe) for build, exe in zip((args.stock, args.vive), programs)]
    if outputs[0] != outputs[1]:
        raise ValueError("formatted lines differ")
    print(f"Matched {len(outputs[0])} formatted-line bytes and {compare_programs(*programs)} terminal bytes.")
