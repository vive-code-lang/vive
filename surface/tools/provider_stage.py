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


def stage_provider(provider_path, directory, *, lake=None, engine='interpreted', batch=None):
    """Copy captured bytes, then admit only the exact relocated Core closure.

    Core remains the import resolver. Absolute imports load outside this private
    tree and fail membership validation; unsupported symlink imports normally
    fail loading because symlinks are never cloned. No interface equality or
    execution/profile authority follows from successful materialization.
    """
    requested = Path(provider_path).absolute()
    if requested.resolve(strict=True) != Path(os.path.abspath(requested)):
        raise ValueError('provider staging requires a nonsymlink entry path')
    original = provider_snapshot.capture(requested, lake=lake, engine=engine, batch=batch)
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
    expected_entry = mapping[original.entry]
    staged = provider_snapshot.capture(expected_entry, lake=lake, engine=engine, batch=batch)
    expected = tuple((str(mapping[name]), text) for name, text in original.sources)
    if (staged.entry != str(expected_entry) or staged.sources != expected or
            any(not Path(name).is_relative_to(directory) for name, _ in staged.sources)):
        raise ValueError('provider staging requires the exact relocated source closure')
    return StagedProvider(original, staged, mapping)
