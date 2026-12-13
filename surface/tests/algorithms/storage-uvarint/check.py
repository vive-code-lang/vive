"""Replay independently recorded storage-key bytes, truncated inputs and subviews."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from surface.tests.cross_layer.byte_tape import Case, Entry, main


def entries():
    reader = json.loads((HERE / 'cases.json').read_text())
    for table, entry in [('wire', 'read'), ('windows', 'window')]:
        cases = []
        for r in reader[table]:
            data = bytes.fromhex(r['hex'])
            bounds = (r['first'], r['last']) if table == 'windows' else ()
            answer = (1, *r['answer']) if r['answer'] is not None else (0, 0, 0)
            cases.append(Case(r['id'], data, bounds, None if r.get('trap') else answer, data))
        yield Entry(entry, False, 3, cases)

    writer = json.loads((HERE / 'writer/cases.json').read_text())
    cases = []
    for r in writer['canonical']:
        wire = bytes.fromhex(r['hex'])
        blank = b'\xaa' * len(wire)
        inputs = (r['value'],)
        for label, tail in [('exact', b''), ('tail', b'\xfa\x90')]:
            cases.append(Case(r['id'] + '-' + label, blank + tail, inputs, (len(wire),), wire + tail))
        cases.append(Case(r['id'] + '-short', blank[:-1], inputs, None, blank[:-1]))
    yield Entry('write', True, 1, cases)
    yield Entry('window_write', True, 1, [
        Case(r['id'], bytes.fromhex(r['backing']), (r['first'], r['last'], r['value']),
             None if r['width'] is None else (r['width'],), bytes.fromhex(r['final']))
        for r in writer['windows']])


if __name__ == '__main__':
    main([(HERE / 'source.vive', list(entries()))])
