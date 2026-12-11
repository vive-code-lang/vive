"""Freeze a bounded Core provider closure without merging lexical file scopes."""
from dataclasses import dataclass
import os
from pathlib import Path

from surface.tools import provider_snapshot
from surface.tools.core_interface import installed_root
from surface.tools.native_driver import CORE


@dataclass(frozen=True)
class StagedProvider:
    original: provider_snapshot.ProviderSnapshot
    staged: provider_snapshot.ProviderSnapshot
    mapping: dict
    library_root: Path | None = None
    source_root: Path | None = None

    def check_staged(self, **query):
        """Reload the staged closure before consuming its checked declarations."""
        if self.library_root is not None:
            query['library_root'] = self.library_root
        return self.staged.require_current(**query)


def stage_provider(provider_path, directory, *, additional=(), source_root=None, lake=None, engine='interpreted', batch=None):
    """Copy captured bytes, then admit only the exact relocated Core closure.

    Core remains the import resolver. Absolute imports load outside this private
    tree and fail membership validation; unsupported symlink imports normally
    fail loading because symlinks are never cloned. No interface equality or
    execution/profile authority follows from successful materialization.
    """
    requested = [Path(path).absolute() for path in (provider_path, *additional)]
    for path in requested:
        if path.resolve(strict=True) != Path(os.path.abspath(path)):
            raise ValueError('provider staging requires a nonsymlink entry path')
    original = provider_snapshot.capture(*requested, lake=lake, engine=engine, batch=batch)
    paths = [Path(name) for name, _ in original.sources]
    directory = Path(directory).absolute()
    directory.mkdir(mode=0o700)
    directory = directory.resolve(strict=True)
    # A dotted import can climb above the directory shared by all its files.
    bases = [path.parent for path in paths] + list(original.module_roots)
    if source_root is not None:
        bases.append(source_root)
    root = installed_root()
    core = root if root == CORE else root / 'core'
    # Value modules select providers by installation path. Physical Core
    # imports need a private installation only for redirected bundled paths.
    installed = (any(path.is_relative_to(root / 'surface/std') for path in paths) or
                 any(Path(target).is_relative_to(core / 'std') for _, target in original.aliases))
    if installed:
        bases.append(root)
    common = Path(os.path.commonpath(bases))
    library_root = directory / root.relative_to(common) if installed else None

    def relocate(path):
        # A wheel keeps Core std beside Surface. A private installation
        # uses the same core/std and surface/std layout as a checkout.
        if installed and core == root and path.is_relative_to(core / 'std'):
            path = root / 'core' / path.relative_to(core)
        return directory / path.relative_to(common)

    mapping = {str(path): relocate(path) for path in paths}
    for name, text in original.sources:
        target = mapping[name]
        target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        with target.open('xb') as stream:
            stream.write(text.encode('utf-8'))
        target.chmod(0o600)
    relocated = [mapping[root] for root in original.roots]
    staged = provider_snapshot.capture(*relocated, lake=lake, engine=engine, batch=batch,
                                      library_root=library_root)
    expected = tuple((str(mapping[name]), text) for name, text in original.sources)

    redirects = tuple((str(relocate(Path(request))), str(relocate(Path(target))))
                      for request, target in original.aliases)
    if (staged.roots != tuple(map(str, relocated)) or staged.sources != expected or
            staged.aliases != redirects or
            any(not Path(name).is_relative_to(directory) for name, _ in staged.sources)):
        raise ValueError('provider staging requires the exact relocated source closure')
    return StagedProvider(original, staged, mapping, library_root,
                          relocate(source_root) if source_root is not None else None)
