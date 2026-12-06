"""Command-line interface for the installed compiler."""
import os
from pathlib import Path
import sys

from . import _package, compiler


def main():
    args = sys.argv[1:]
    if args == ["--version"]:
        from importlib.metadata import version
        print(version("vive-compiler"))
        return
    if not args or args[0] in ("--help", "-h"):
        print("vive check FILE | run FILE | export FILE PROCEDURE SYMBOL | export-many ...\n"
              "vive signature FILE_OR_PROJECT [--entry NAME]\n"
              "vive inspect FILE PROCEDURE (PC | line:N) [--shorten] [--try LINE]...\n"
              "vive loops FILE PROCEDURE [--proc INSTANCE] [--json]\n"
              "vive package --help | build PROJECT | test PROJECT | run PROJECT")
        return
    cmd = args[0]
    project = cmd in ("build", "test", "lock", "deps", "package")
    if cmd in ("check", "run", "signature"):
        path = Path(args[1]) if len(args) > 1 and not args[1].startswith("-") else Path(".")
        project = path.is_dir() or path.suffix in (".toml", ".vpkg")
    if project:
        command, env = _package(*(args[1:] if cmd == "package" else args))
        os.execve(command[0], command, env)
    if cmd == "run":
        args[0] = "reference"
    os.execv(compiler, [compiler, *args])


if __name__ == "__main__":
    main()
