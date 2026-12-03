"""Ordinary checked providers built with the FFmpeg compiler and Core runtime."""
from dataclasses import dataclass, field, replace
from collections.abc import Callable
from importlib import import_module
from pathlib import Path
from pkgutil import iter_modules
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from avutil.local_exports import NativeLibrary
    from core.tools.observations import Observer

ConfigFlags = str | tuple[str, ...]


@dataclass(frozen=True)
class Package:
    feature: str
    patch: str
    caller: str
    roots: tuple[str, ...]
    library: Callable[[Path, Path, str, Path], Path]
    native_options: tuple[str, ...] = ()
    additional_callers: tuple[tuple[str, tuple[str, ...]], ...] = ()
    configured_roots: tuple[tuple[ConfigFlags, str], ...] = ()
    native_patches: tuple[str, ...] = ()
    caller_conditions: tuple[tuple[str, ConfigFlags], ...] = ()
    caller_features: tuple[tuple[str, ConfigFlags, tuple[str, ...]], ...] = ()

    # Products bundled by several standalone builds name their common source.
    shared_products: tuple[tuple[str, str], ...] = field(default=(), kw_only=True)
    configure_patches: tuple[str, ...] = field(default=(), kw_only=True)
    native_gpl_pkgconfig: tuple[tuple[str, str], ...] = field(default=(), kw_only=True)
    additional_components: tuple[tuple[str, str], ...] = field(default=(), kw_only=True)
    shared_headers: tuple[str, ...] = field(default=(), kw_only=True)
    co_compiled: tuple[tuple[str, "NativeLibrary"], ...] = field(default=(), kw_only=True)

    observer: "Observer | None" = field(default=None, kw_only=True)
    module: str | None = field(default=None, kw_only=True, compare=False)

    # Source-only command components are linked into this program after configure.
    program_library: tuple[str, str] | None = None
    native_pkgconfig: tuple[tuple[str, str], ...] = field(default=(), kw_only=True)
    stock_pkgconfig: tuple[tuple[str, str], ...] = ()

    @property
    def upstream_patch(self):
        return "../" + self.patch.removesuffix(".patch")

    @property
    def upstream_fixes(self):
        return tuple(f"../{self.directory}/{name.removesuffix('.patch')}" for name in self.native_patches)

    @property
    def directory(self):
        return str(Path(self.patch).parent)


def iter_packages(preferred=None):
    names = sorted((item.name for item in iter_modules(__path__)), key=lambda n: (n != preferred, n))
    for name in names:
        module = import_module(f"{__name__}.{name}")
        packages = module.packages if hasattr(module, "packages") else (module.package,)
        for package in packages:
            yield replace(package, module=name)


def discover_packages():
    return tuple(iter_packages())


def find_package(feature, module=None):
    for package in iter_packages(module or feature.replace("-", "_")):
        if package.feature == feature:
            return package
    raise ValueError(f"unknown FFmpeg provider {feature!r}")


def external_archive(build):
    """Use an adapter's separately linked roots so the registered caller can be inspected."""
    def library(link, compiler, cc, runtime, *, local_exports=False):
        return build(link, runtime.parent, compiler, cc, local_exports=local_exports)
    return library


def roots(groups):
    return tuple(name for group in groups.values() for name in group)


def add_native_options(flags, packages):
    selected = set()
    for flag in flags:
        key, separator, values = flag.partition("=")
        if separator and key.startswith("--enable-"):
            selected.update((key, value) for value in values.split(","))
    for package in packages:
        for flag in package.native_options:
            key, separator, values = flag.partition("=")
            if not separator:
                if flag not in flags:
                    flags.append(flag)
                continue
            missing = [value for value in values.split(",") if (key, value) not in selected]
            if missing:
                flags.append(key + "=" + ",".join(missing))
                selected.update((key, value) for value in missing)
