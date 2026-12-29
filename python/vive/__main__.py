"""Command-line interface for the installed compiler."""
import os
import sys

from . import _binary, _home, _package, _version
from .commands import USAGE, dispatch


def main():
    args = sys.argv[1:]
    if args == ["--version"]:
        print(_version())
        return
    route, args = dispatch(args)
    if route == "guide":
        from .guide import main as guide_main
        with open(os.path.join(_home, "revision")) as revision:
            return guide_main(args, _version(), revision.read().strip())
    if route == "help":
        print(USAGE)
        return
    if route in ("package", "show", "migrate"):
        if not sys.flags.isolated:
            if route == "package":
                command, env = _package(*args)
                os.execve(command[0], command, env)
            os.execv(sys.executable, [sys.executable, "-I", "-m", "vive", route, *args])
        if route == "show":
            from .tools.packages.show import main as package_main
        elif route == "migrate":
            from .tools.packages.migrate import main as package_main
        else:
            from .tools.packages.build import main as package_main
        return package_main(args, compiler_path=_binary)
    if route == "host":
        if not sys.flags.isolated:
            script = os.path.join(_home, "surface/tools/driver_host.py")
            os.execv(sys.executable, [sys.executable, "-I", script, *args])
        sys.path.insert(0, _home)
        from surface.tools.driver_host import main as host_main
        return host_main(args)
    if route == "lsp":
        os.environ["VIVE_EDITOR_PYTHON"] = sys.executable
    if route in ("surface", "lsp"):
        args = [route, *args]
    os.execv(_binary, [_binary, *args])


if __name__ == "__main__":
    sys.exit(main())
