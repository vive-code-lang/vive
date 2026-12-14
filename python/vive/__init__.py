"""Compile Vive programs with the installed toolchain."""
import os
import sys

_home = os.path.dirname(os.path.realpath(__file__))
_binary = os.path.join(_home, "libexec/vive/bin/compiler")
__all__ = ["compiler", "runtime", "stdlib", "cmake", "build", "build_extension", "export", "export_package"]


def __dir__():
    return sorted(globals().keys() | set(__all__))


def __getattr__(name):
    # File commands can exec the compiler without loading the Python build API.
    if name in __all__:
        from . import _api
        value = getattr(_api, name)
        globals()[name] = value
        return value
    raise AttributeError(f"module 'vive' has no attribute {name!r}")


def _version():
    with open(os.path.join(_home, "version")) as file:
        return file.read().strip()


def _package(*args):
    # Keep the package driver's private modules and overrides out of the caller.
    return ([sys.executable, "-I", os.path.join(_home, "tools/packages/build.py"), *args],
            dict(os.environ, VIVE_PACKAGE_CORE=_binary))
