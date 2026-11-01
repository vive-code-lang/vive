"""Check the frozen value boundary; physical owner execution has its own replay."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.resource_forwarding_fixtures import CORPUS, HERE, cases_for, fixture, refuse
from surface.tests.component.test_resource_modules import library
from surface.tools import context, edit


class ResourceForwarders(unittest.TestCase):
    def test_apis_and_nominals_equal_explicit_wrappers(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            aliases = load(fixture(root/'alias'), library())
            explicit = load(fixture(root/'explicit', 'explicit'), library())
            self.assertEqual(aliases.api(), explicit.api())
            self.assertEqual(aliases.api('ordinary')['functions']['ordinary']['parameters'],
                             [['value', 'worker.Value']])
            self.assertEqual(aliases.api('mirrored')['functions']['mirrored']['result'], 'mirror.Report')
            self.assertNotIn('Lease', json.dumps(aliases.api()))
            for name in ('worker', 'mirror'):
                self.assertEqual(aliases.resources[name+'.Lease'].text, name+'.finish')
                self.assertEqual(aliases.externals[name+'.finish'].procedure, 'finish')
            for entry in CORPUS['entries']:
                for strategy in ('inline', 'shared'):
                    source, mapping = (Emitter(aliases).program_export(entry) if strategy == 'inline'
                                       else emit_shared(aliases, entry))
                    self.assertIn('call finish ', source)
                    self.assertNotIn('call worker.finish ', source)
                    self.assertNotIn('call mirror.finish ', source)
                    self.assertIn('entry.vive', {row['source'] for row in mapping})

    def test_located_refusals_include_acquisition_through_an_alias(self):
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as temporary:
                entry = refuse(Path(temporary), case)
                with self.assertRaises(Diagnostic) as caught: load(entry, library())
                self.assertEqual(caught.exception.code, case['diagnostic'])
                self.assertEqual(caught.exception.token.source, case['target'])
                if case['id']=='held-caller':
                    self.assertIn('acquiring', caught.exception.message)

    def test_provider_remains_required(self):
        with tempfile.TemporaryDirectory() as temporary:
            with self.assertRaises(Diagnostic) as caught: load(fixture(temporary))
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
            self.assertIn('explicit checked Core library', caught.exception.message)

    def test_context_retains_alias_and_private_provider_dependencies(self):
        with tempfile.TemporaryDirectory() as temporary:
            entry = fixture(temporary)
            reply = context.inspect(entry, 'chained', library=library(), dependencies=True)
            self.assertEqual(reply['functions']['chained']['declaration'], 'pub chained = b.ordinary();')
            self.assertEqual(reply['functions']['bridge.ordinary']['bound_literals'], [['flow', 0]])
            self.assertEqual(reply['resources']['worker.Lease']['trap_finalizer'], 'worker.finish')
            self.assertEqual(reply['functions']['worker.finish']['body'], 'Core binding')
            before = {p.name:p.read_bytes() for p in Path(temporary).glob('*.vive')}
            with self.assertRaises(edit.EditError) as caught:
                edit.apply(entry, 'chained', reply['revision'], '{return 0;}')
            self.assertEqual(caught.exception.code, 'E_ENTRY')
            self.assertEqual(before, {p.name:p.read_bytes() for p in Path(temporary).glob('*.vive')})

    def test_bound_case_selection_preserves_original_literal_oracles(self):
        self.assertEqual({entry:len(cases_for(entry)) for entry in CORPUS['entries']},
                         {'run':43, 'mirrored':43, 'ordinary':32, 'inspected':2, 'chained':32})
        holdout = next(c for c in cases_for('ordinary') if c['id']=='ordinary-value-five')
        trap = next(c for c in cases_for('inspected') if c['id']=='trap-flow-3')
        self.assertEqual(holdout['inputs'][1:], trap['inputs'][1:])
        self.assertEqual(holdout['provider'], trap['provider'])
        self.assertNotEqual(holdout['expected'], trap['expected'])


if __name__ == '__main__': unittest.main()
