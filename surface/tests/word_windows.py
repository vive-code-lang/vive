"""Pass the recorded host views to the current word-span clients."""
import json
from pathlib import Path

from surface.tools.json_wire import encode
from surface.tools.native_frontend import request

ROOT = Path(__file__).parent / 'libraries/word-spans'


def cases(suite):
    return json.loads((ROOT / suite / 'CASES.json').read_text())


def observation(row):
    if 'expected' in row:
        words = row['expected']['words']
        if words:
            return {'status': 'ok', 'result': encode(words[0])}
    elif row['source']['status'] == 'ok':
        kind, value = row['source']['reply'], row['source']['value']
        if kind in ('Ok', 'Err'):
            fields = value if isinstance(value, list) else ([] if value is None else [value])
            value = {'tag': kind, 'payload': fields}
        return {'status': 'ok', 'result': value}
    return {'status': 'err', 'result': None}


def replay(test, file, rows):
    for route in rows:
        entry = route['entry']
        if 'backing' in route:
            row = route
        else:
            # Alias and module studies reuse these earlier, independent answers.
            reuse = route['reuse']
            origins = json.loads((ROOT / file).parent.joinpath(reuse['path']).read_text())
            row = next(r for r in origins[reuse['group']] if r['id'] == reuse['id'])
        parent = row['backing'][row['begin']:row['end']]
        span = 'span:' + ','.join(map(str, parent))
        args = row['inputs']
        if 'public_input_indices' in route:
            args = [args[i] for i in route['public_input_indices']]
        if entry == 'wide_window':
            first, last, tag, left, middle, right = args
            packet = ({'tag': 'Ok', 'payload': [left, bool(middle), right]} if tag else
                      {'tag': 'Err', 'payload': [left]})
            args = [first, last, packet]
        inputs = [*args, span] if entry == 'reordered' else [span, *args]
        with test.subTest(row=route['id'], entry=entry):
            result = request('run', path=ROOT / file, entry=entry, inputs=encode(inputs))
            test.assertEqual(result['observation'], observation(row))
