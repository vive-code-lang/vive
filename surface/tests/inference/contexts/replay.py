"""Replay the independent word outcomes through typed Surface, Reference and C."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from core.tests.integration.reference_cases import Call, check_calls
from core.tests.integration.scalar_cases import CORE
from surface.tests.propagation.transport import caller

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
    expected = [dict(inputs=c['inputs'], ok=c['expected']['status'] == 'returned',
                     words=c['expected']['words'], fault=None) for c in cases]
    calls = [Call('expose', tuple(c['inputs']),
                  (c['words'][0] if width == 1 else c['words']) if c['ok'] else None)
             for c in expected]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / 'shapes.vive').write_bytes((root / 'shapes.vive').read_bytes())
        path = work / item['source']
        path.write_text(source + '\n' + adapter(item['source'], entry, width))
        check_calls(path, calls, CORE)
        worker, main, executable = work / 'worker.c', work / 'caller.c', work / 'run'
        worker.write_bytes(subprocess.check_output([
            CORE / '.lake/build/bin/nativeC', 'export', path, 'expose', 'vive_outcome']))
        main.write_text(caller(1, width))
        subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', *flags,
                        '-I', CORE / 'runtime', worker, main, '-o', executable], check=True)
        actual = subprocess.check_output([executable, *(str(c['inputs'][0]) for c in cases)])
        assert [json.loads(row) for row in actual.splitlines()] == expected, (item, actual, expected)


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
