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
        if not sys.flags.isolated:
            command, env = _package(*args)
            os.execve(command[0], command, env)
        from .tools.packages.build import main as package_main
        return package_main(args, compiler_path=compiler)
    if route == "host":
        if not sys.flags.isolated:
            script = _ROOT / "surface/tools/driver_host.py"
            os.execv(sys.executable, [sys.executable, "-I", script, *args])
        sys.path.insert(0, str(_ROOT))
        from surface.tools.driver_host import main as host_main
        return host_main(args)
    if route == "lsp":
        os.environ["VIVE_EDITOR_PYTHON"] = sys.executable
    if route in ("surface", "lsp"):
        args = [route, *args]
    os.execv(compiler, [compiler, *args])


if __name__ == "__main__":
    sys.exit(main())
