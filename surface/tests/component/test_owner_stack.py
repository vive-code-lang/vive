"""Bounded ordinary acquisition admission; physical effects have separate oracles."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.component.test_nested_owners import interface as old_interface

HERE = Path(__file__).parents[1] / 'resources/stack-four'


def library(pair=False, output=None):
    schema = old_interface()
    template = schema['procedures'][0]
    schema['procedures'] = [p for p in schema['procedures'] if not p['name'].startswith('open_')]
    for name in ('a', 'b', 'c', 'd'):
        proc = copy.deepcopy(template); proc['name'] = 'open_' + name
        schema['procedures'].append(proc)
    if pair:
        proc = copy.deepcopy(next(p for p in schema['procedures'] if p['name'] == 'read'))
        first = proc['formals'][0]; first['name'] = 'first'
        second = copy.deepcopy(first); second['name'] = 'second'
        proc.update(name='pair', formals=[first, second, proc['formals'][1]])
        schema['procedures'].append(proc)
    return CoreLibrary.for_source(HERE / 'library.vive', schema, output)


class OrdinaryOwnerStack(unittest.TestCase):
    def test_three_and_four_source_roots_emit_both_call_strategies(self):
        checked = load(HERE / 'program.vive', library())
        for entry in ('run3', 'run4'):
            with self.subTest(entry=entry):
                Emitter(checked).program_export(entry)
                emit_shared(checked, entry)

    def test_new_refusals_keep_their_specific_boundaries(self):
        rows = json.loads((HERE / 'NEIGHBORS.json').read_text())['negative']
        self.assertEqual(len(rows), 8)
        adoption = json.loads((HERE.parent / 'count-four/ADOPTION.json').read_text())
        for row in rows:
            if row['id'] == 'count-two-owners':
                self.assertEqual((HERE / row['source']).read_text(), adoption['original_source'])
                checked = load(HERE / row['source'], library())
                self.assertEqual(checked.count_resource_owner_limit, 4)
                continue
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                load(HERE / row['source'], library(pair='provider' in row['id']))
            self.assertEqual(caught.exception.code, row['expected_diagnostic'])
            if row['id'] == 'five-live-owners':
                self.assertIn('at most 4', caught.exception.message)

    def test_counted_and_incoming_single_owner_controls_stay_admitted(self):
        for row in json.loads((HERE / 'NEIGHBORS.json').read_text())['positive_controls']:
            with self.subTest(case=row['id']):
                load(HERE / row['source'], library())

    def test_complete_module_resource_graph_preserves_four_binding_identities(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            text = (HERE / 'program.vive').read_text().replace('module cursor_merge;', 'module lease_scan;')
            for domain in ('Byte', 'Code', 'Flow'):
                text = text.replace('domain ' + domain + ' =', 'pub domain ' + domain + ' =')
            (root / 'lease_scan.vive').write_text(text)
            source = root / 'client.vive'
            source.write_text('module client; import lease_scan as m; '
                              'pub run(flow:m.Flow,value:m.Byte)->Result[m.Byte,m.Code]{'
                              'return m.run4(flow,value);}')
            checked = load(source, library(output=root))
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')


if __name__ == '__main__':
    unittest.main()
