"""Command-line interface for the installed compiler."""
import os
import sys

from . import _ROOT, _package, compiler
from .commands import USAGE, dispatch


def main():
    args = sys.argv[1:]
    if args == ["--version"]:
        from importlib.metadata import version
        print(version("vive-compiler"))
        return
    route, args = dispatch(args)
    if route == "help":
        print(USAGE)
        return
    if route == "package":
        command, env = _package(*args)
        os.execve(command[0], command, env)
    if route == "host":
        script = _ROOT / "surface/tools/driver_host.py"
        os.execv(sys.executable, [sys.executable, "-I", script, *args])
    if route == "surface":
        args = ["surface", *args]
    os.execv(compiler, [compiler, *args])


if __name__ == "__main__":
    main()
