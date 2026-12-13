"""Replay the independent word outcomes through typed Surface, Reference and C."""
import json
from pathlib import Path
import tempfile

from surface.tests.fixtures.word_outcomes import check_outcomes

HERE = Path(__file__).resolve().parent


def adapter(source, entry, width):
    call = f'{entry}(s.N(input))?'
    if width == 1:
        return f'pub fn expose(input:word):word => word({call})\n'
    if source.startswith('boxed'):
        arms = '    Boxed(n) => return 0, word(n)\n'
    elif source.startswith('propagated'):
        arms = '    Ok(n) => return 0, word(n)\n    Err(n) => return 1, word(n)\n'
    else:
        arms = '    Value(n) => return 0, word(n)\n    Empty => return 1, 0\n'
    return f'pub fn expose(input:word) -> tag:word, value:word\n  match {call}\n{arms}'


def replay(root, item, cases, source, flags=('-O2',)):
    entry, width = item['entry'], item['width']
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / 'shapes.vive').write_bytes((root / 'shapes.vive').read_bytes())
        path = work / item['source']
        path.write_text(source + '\n' + adapter(item['source'], entry, width))
        check_outcomes(path, 'expose', width, cases, flags)


def corpus(root):
    data = json.loads((root / 'cases.json').read_text())
    for item in data['entries']:
        cases = [c for c in data['cases'] if c['source'] == item['source'] and c['entry'] == item['entry']]
        yield item, cases, (root / item['source']).read_text()


if __name__ == '__main__':
    for flags in (['-O0'], ['-O2'], ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']):
        count = 0
        for root in (HERE, HERE / 'isolated'):
            for item, cases, source in corpus(root):
                replay(root, item, cases, source, flags)
                count += len(cases)
        print(f"Matched {count} Reference/native outcomes with {' '.join(flags)}.")
