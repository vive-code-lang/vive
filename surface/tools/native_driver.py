"""Build or execute emitted Core through its public toolchain."""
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


def tool(name):
    if INSTALLED and name == 'nativeC':
        return str(COMPILER)
    path = CORE / '.lake/build/bin' / name
    if not path.is_file():
        raise RuntimeError(f'Core tool {name} is unavailable; build the pinned core toolchain first')
    return str(path)


def command(args, *, timeout=60, env=None):
    result = subprocess.run([str(x) for x in args], cwd=CORE, capture_output=True,
                            text=True, timeout=timeout, env=env)
    if result.returncode:
        raise RuntimeError(f'tool failed ({result.returncode}): {args[0]}\n{result.stderr[-3000:]}')
    return result.stdout
