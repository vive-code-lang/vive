"""Locate the Vive toolchain and run the host compiler."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
COMPILER = ROOT / 'libexec/vive/bin/compiler'
INSTALLED = COMPILER.is_file()
CORE = ROOT if INSTALLED else ROOT / 'core'


def licenses():
    if INSTALLED:
        from vive._api import _licenses
        return _licenses()
    return ROOT


def command(args, *, timeout=60):
    result = subprocess.run([str(x) for x in args], cwd=CORE, capture_output=True,
                            text=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f'tool failed ({result.returncode}): {args[0]}\n{result.stderr[-3000:]}')
    return result.stdout
