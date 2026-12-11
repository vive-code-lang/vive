"""Callable entry point for Python tools which use the native Surface CLI."""
import subprocess
import sys

from python.vive.commands import HOST_COMMANDS
from surface.tools.native_frontend import BINARY


def main(argv=None):
    args = list(sys.argv[1:] if argv is None else argv)
    if args and args[0] in HOST_COMMANDS:
        from surface.tools.driver_host import main as host
        return host(args)
    completed = subprocess.run([str(BINARY), *args], capture_output=True, text=True)
    sys.stdout.write(completed.stdout)
    sys.stderr.write(completed.stderr)
    return completed.returncode


if __name__ == '__main__':
    raise SystemExit(main())
