"""Preview spacing for a standalone Surface source; never overwrite the input."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from scripts.spec_grammar import SOURCE, pieces
from surface.tools.package_review import review


def spacing(source):
    """Keep layout, comments, literals, generic applications and adjacent operators intact."""
    previous = None
    end = 0
    chunks = []
    for start, kind, text in pieces(SOURCE, source):
        if kind == 'skip':
            if not text.isspace():
                previous = None
            continue
        if text in ('import', 'module'):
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


def preview(path):
    original = path.read_bytes()
    candidate = spacing(original.decode('utf-8')).encode('utf-8')
    with TemporaryDirectory(prefix='vive-format-') as directory:
        roots = [Path(directory) / name for name in ('before', 'after')]
        for root, content in zip(roots, (original, candidate)):
            root.mkdir()
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="preview"\nversion="1"\n')
            (root / 'lib.vive').write_bytes(content)
        report = review(*roots)
        if any(report[key] for key in ('changed_contracts', 'changed_workers', 'changed_effects', 'changed_providers')):
            raise ValueError('spacing changed checked program; no preview emitted')
    if path.read_bytes() != original:
        raise ValueError('source changed during formatting; rerun preview')
    return candidate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    args = parser.parse_args()
    try:
        result = preview(args.source)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    sys.stdout.buffer.write(result)


if __name__ == '__main__':
    main()
