"""Preview checked spacing for one Surface source; never overwrite the input."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from core.tools.packages.build import compiler_binary
from core.tools.packages.compiler import package_compiler
from core.tools.packages.comparison import compare, review, snapshot
from core.tools.packages.staging import stage
from scripts.spec_grammar import SOURCE, SourceError, pieces
from surface.tools.source_file import open_regular


def spacing(source, *, standalone=True):
    """Edit only horizontal gaps at delimiters and bindings, never the tokens."""
    previous = None
    end = copied = 0
    chunks = []
    for start, kind, text in pieces(SOURCE, source):
        if kind == 'skip':
            # Comments and line boundaries also protect the spaces beside them.
            if text.strip(' \t'):
                previous = None
            continue
        if standalone and text in ('import', 'module'):
            raise SourceError(start, 'standalone preview cannot check imports or a module header; use --package ROOT')
        if previous is not None:
            # [5 -2] and [5-2] are different lists. Leave operand gaps alone.
            gap = None
            if text in (',', ')', ']') or previous in ('(', '['):
                gap = ''
            elif previous in (',', ':=') or text == ':=':
                gap = ' '
            if gap is not None and source[end:start] != gap:
                chunks.extend((source[copied:end], gap))
                copied = start
        previous = text
        end = start + len(text)
    if not chunks:
        return source
    chunks.append(source[copied:])
    return ''.join(chunks)


def _candidate(path, data, *, standalone):
    source = data.decode('utf-8')
    try:
        candidate = spacing(source, standalone=standalone)
    except SourceError as error:
        raise error.at(source, path) from error
    return data if candidate is source else candidate.encode('utf-8')


def _check(report):
    for key in ('changed_contracts', 'changed_workers', 'changed_effects', 'changed_providers'):
        if changes := report[key]:
            raise ValueError(f'spacing changed checked program; no preview emitted ({key}: {next(iter(changes))})')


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
        with open_regular(source) as (stream, _):
            candidate = _candidate(source, stream.read(), standalone=False)
        stage(state, root, after, {source: candidate})
        proposed = snapshot(after, (), binary, compiler, work)
        _check(compare(state, proposed))
        proposed.verify()
    state.verify()
    if package.resolve(strict=True) != root or path.resolve(strict=True) != source:
        raise ValueError('package selection changed during formatting; rerun preview')
    return candidate


def preview(path, package=None):
    with TemporaryDirectory(prefix='vive-format-') as directory:
        work = Path(directory).resolve(strict=True)
        if package is not None:
            return _package_preview(path, package, work)
        original = path.read_bytes()
        candidate = _candidate(path, original, standalone=True)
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
