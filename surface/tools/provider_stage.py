"""Freeze a bounded Core provider closure without merging lexical file scopes."""
from dataclasses import dataclass
import os
from pathlib import Path

from surface.tools import provider_snapshot


@dataclass(frozen=True)
class StagedProvider:
    original: provider_snapshot.ProviderSnapshot
    staged: provider_snapshot.ProviderSnapshot
    mapping: dict

    def check_staged(self, *, lake=None, engine='interpreted'):
        """Reload the staged closure before consuming its checked declarations."""
        return self.staged.require_current(lake=lake, engine=engine)


def stage_provider(provider_path, directory, *, additional=(), lake=None, engine='interpreted', batch=None):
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
    common = Path(os.path.commonpath([str(path.parent) for path in paths]))
    directory = Path(directory).absolute()
    directory.mkdir(mode=0o700)
    directory = directory.resolve(strict=True)
    mapping = {str(path): directory / path.relative_to(common) for path in paths}
    for name, text in original.sources:
        target = mapping[name]
        target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        with target.open('xb') as stream:
            stream.write(text.encode('utf-8'))
        target.chmod(0o600)
    relocated = [mapping[root] for root in original.roots]
    staged = provider_snapshot.capture(*relocated, lake=lake, engine=engine, batch=batch)
    expected = tuple((str(mapping[name]), text) for name, text in original.sources)
    if (staged.roots != tuple(map(str, relocated)) or staged.sources != expected or
            any(not Path(name).is_relative_to(directory) for name, _ in staged.sources)):
        raise ValueError('provider staging requires the exact relocated source closure')
    return StagedProvider(original, staged, mapping)
