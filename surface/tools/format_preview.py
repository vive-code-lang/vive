"""Preview checked spacing for one Surface source; never overwrite the input."""
import argparse
from pathlib import Path
from shutil import copyfileobj
import sys
from tempfile import TemporaryDirectory

from core.tools.packages.build import compiler_binary
from core.tools.packages.compiler import package_compiler
from core.tools.packages.manifest import resolve
from scripts.spec_grammar import SOURCE, pieces
from core.tools.packages.comparison import compare, review, snapshot
from surface.tools.source_file import open_regular


def spacing(source, *, standalone=True):
    """Keep layout, comments, literals, generic applications and adjacent operators intact."""
    previous = None
    end = 0
    chunks = []
    for start, kind, text in pieces(SOURCE, source):
        if kind == 'skip':
            if not text.isspace():
                previous = None
            continue
        if standalone and text in ('import', 'module'):
            raise ValueError('preview requires a standalone file without imports or a module header')
        gap = source[end:start]
        if previous is not None and not gap.strip(' \t'):
            if text == ',' or text == ')' or previous == '(':
                gap = ''
            elif previous == ',' or previous == ':=' or text == ':=':
                gap = ' '
        chunks.extend((gap, text))
        previous = text
        end = start + len(text)
    chunks.append(source[end:])
    return ''.join(chunks)


def _check(report):
    if any(report[key] for key in ('changed_contracts', 'changed_workers', 'changed_effects', 'changed_providers')):
        raise ValueError('spacing changed checked program; no preview emitted')


def _stage(state, root, source, after):
    # Admission discovers sibling imports that need not occur in the manifest.
    manifests = {}
    files = set()
    selected = False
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
            if file == source:
                # Receipts list both sides of a binding, even when unused.
                if any(source in (base / a, base / b) for a, b in pkg.providers.items()):
                    raise ValueError('cannot preview a provider binding as a checked source')
                selected = True
    if not selected:
        raise ValueError(f'{source} is not a checked source of this package')

    for file in files:
        if not file.is_relative_to(root) or file.resolve(strict=True) != file:
            raise ValueError(f'package preview requires direct files inside the package: {file}')
        target = after / file.relative_to(root)
        target.parent.mkdir(parents=True, exist_ok=True)
        with open_regular(file) as (stream, _):
            if file == source:
                candidate = spacing(stream.read().decode('utf-8'), standalone=False).encode('utf-8')
                target.write_bytes(candidate)
            else:
                with target.open('wb') as output:
                    copyfileobj(stream, output)

    # An absolute dependency could otherwise keep pointing at the unedited tree.
    if {p.identity: p.path for p in resolve(after, ())} != manifests:
        raise ValueError('package preview requires relative local dependencies')
    return candidate


def _package_preview(path, package, work):
    root = package.resolve(strict=True)
    source = path.resolve(strict=True)
    if not root.is_dir() or not source.is_relative_to(root) or source.suffix != '.vive':
        raise ValueError('select a .vive source inside the package directory')
    if path.absolute() != source:
        raise ValueError('select a direct source path without symbolic links or parent traversal')

    binary = compiler_binary()
    after = work / 'after'
    with package_compiler(binary) as compiler:
        state = snapshot(root, (), binary, compiler, work)
        candidate = _stage(state, root, source, after)
        proposed = snapshot(after, (), binary, compiler, work)
        _check(compare(state, proposed))
        proposed.verify()
    state.verify()
    if package.resolve(strict=True) != root or path.resolve(strict=True) != source:
        raise ValueError('package selection changed during formatting; rerun preview')
    return candidate


def preview(path, package=None):
    with TemporaryDirectory(prefix='vive-format-') as directory:
        work = Path(directory)
        if package is not None:
            return _package_preview(path, package, work)
        original = path.read_bytes()
        candidate = spacing(original.decode('utf-8')).encode('utf-8')
        roots = [work / name for name in ('before', 'after')]
        for root, content in zip(roots, (original, candidate)):
            root.mkdir()
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="preview"\nversion="1"\n')
            (root / 'lib.vive').write_bytes(content)
        _check(review(*roots))
    if path.read_bytes() != original:
        raise ValueError('source changed during formatting; rerun preview')
    return candidate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--package', type=Path, metavar='ROOT', help='check in this package directory')
    args = parser.parse_args()
    try:
        result = preview(args.source, args.package)
    except (ValueError, OSError, KeyError) as error:
        parser.error(str(error))
    sys.stdout.buffer.write(result)


if __name__ == '__main__':
    main()
