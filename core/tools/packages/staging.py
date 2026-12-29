"""Stage exactly the selected package graph for a checked source preview."""
from pathlib import Path
from shutil import copyfileobj

from .manifest import resolve
from .replacements import open_regular


def stage(state, root, after, replacements):
    # Admission discovers sibling imports that need not occur in the manifest.
    manifests = {}
    files = set()
    selected = set()
    for pkg, row in state.receipts:
        if pkg.binary:
            raise ValueError('package preview requires source dependencies')
        base = pkg.path.parent
        if not base.is_relative_to(root):
            if pkg.sdk_manifest:
                manifests[pkg.identity] = pkg.path
                continue
            raise ValueError(f'dependency outside the package directory: {pkg.path}')
        manifests[pkg.identity] = after / pkg.path.relative_to(root)
        files.update(pkg.manifest_inputs)
        if pkg.contract:
            if Path(pkg.contract).is_absolute():
                raise ValueError('package preview requires a relative contract path')
            files.add(base / pkg.contract)
        for file in map(Path, row['files']):
            if file.suffix != '.vive':
                raise ValueError(f'package preview requires .vive sources: {file}')
            files.add(file)
            if file in replacements:
                # Receipts list both sides of a binding, even when unused.
                if any(file in (base / a, base / b) for a, b in pkg.providers.items()):
                    raise ValueError('cannot preview a provider binding as a checked source')
                if pkg.identity != state.package:
                    raise ValueError(f'cannot edit a dependency: {file}')
                selected.add(file)
    for source in replacements.keys() - selected:
        raise ValueError(f'{source} is not a checked source of this package')

    for file in files:
        if not file.is_relative_to(root) or file.resolve(strict=True) != file:
            raise ValueError(f'package preview requires direct files inside the package: {file}')
        target = after / file.relative_to(root)
        target.parent.mkdir(parents=True, exist_ok=True)
        with open_regular(file) as (stream, _):
            if file in replacements:
                target.write_bytes(replacements[file])
            else:
                with target.open('wb') as output:
                    copyfileobj(stream, output)

    # An absolute dependency could otherwise keep pointing at the unedited tree.
    if {p.identity: p.path for p in resolve(after, ())} != manifests:
        raise ValueError('package preview requires relative local dependencies')
