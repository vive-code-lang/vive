"""Synthetic declaration controls; Core/native qualification runs separately."""
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared
from surface.compiler.modules import ModuleLibrary
from surface.tests.component.test_consuming_variant_roles import formal, nominal, WORD

HERE = Path(__file__).parents[1] / 'resources/buffered-writer/uncertainty'


def interface():
    declarations = [dict(name=n, params=[], resource=True, hostOwned=False,
                         constructible=False, anchor=None, fields=[])
                    for n in ('Clean', 'Dirty', 'Uncertain')]
    declarations.append(dict(name='WriteState', params=[], alternatives=[
        dict(name='Cleaned', payload=[nominal('Clean')]),
        dict(name='DirtyLeft', payload=[nominal('Dirty'), WORD]),
        dict(name='NoReceipt', payload=[nominal('Uncertain'), WORD])]))
    procs = []
    def add(name, fields):
        procs.append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=fields))
    add('open_writer', [formal('owner', nominal('Clean'), (False, True, False)),
                        formal('data', WORD, (False, True, True))])
    for name, before, after in (('queue', 'Clean', 'Dirty'),
                                ('retry_known', 'Dirty', 'Clean'),
                                ('resolve', 'Uncertain', 'Clean')):
        words = [formal(n, WORD, (True, True, True)) for n in ('a', 'b')] if name == 'queue' else []
        add(name, [formal('owner', nominal(before), (True, False, True)), *words,
                   formal('next', nominal(after), (False, True, False)),
                   formal('data', WORD, (False, False, True))])
    add('flush_outcome', [formal('owner', nominal('Dirty'), (True, False, False)),
                          formal('out', nominal('WriteState'), (False, True, False))])
    for name, kind in (('close_clean', 'Clean'), ('discard_dirty', 'Dirty'),
                       ('release_unknown', 'Uncertain')):
        add(name, [formal('owner', nominal(kind), (True, False, False)),
                   formal('data', WORD, (False, True, True))])
    return dict(procedures=procs, nominals=declarations)


class ConsumingVariantSource(unittest.TestCase):
    def checked(self, source=None, data=None):
        return Checked(source or (HERE / 'source.vive').read_text(),
                       CoreLibrary.for_source(HERE.parent / 'provider.vive', data or interface()))

    def test_stored_consumed_variant_and_both_emitters(self):
        checked = self.checked()
        self.assertTrue(checked._ownership_validated)
        self.assertEqual(checked.externals['flush_outcome'].consumed_inputs, ('owner',))
        for core, _ in (Emitter(checked).program_export('run'), emit_shared(checked, 'run')):
            self.assertIn('call flush_outcome ', core)
            self.assertIn('NoReceipt', core)
            self.assertIn('release_unknown', core)

    def test_frozen_source_refusals(self):
        source = (HERE / 'source.vive').read_text()
        for case in json.loads((HERE / 'ACTORS.json').read_text())['refusals']:
            if 'replace' not in case:
                continue
            self.assertIn(case['replace'], source)
            changed = source.replace(case['replace'], case['with'])
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic):
                self.checked(changed)

    def test_module_adapter_keeps_the_consumed_input_profile_closed(self):
        library = CoreLibrary.for_source(HERE.parent / 'provider.vive', interface())
        adapter = ModuleLibrary(library, {'worker.flush': 'flush_outcome'}, {})
        outcome = self.checked().functions['flush_outcome'].result
        with self.assertRaisesRegex(ValueError, 'standalone Source module'):
            adapter.variant_call('worker.flush', ['owner'], outcome,
                                 {name: name for name in ('Clean', 'Dirty', 'Uncertain')},
                                 (('owner', 'Dirty', 'take'),))

    def test_immediate_selection_uses_same_consumed_frame(self):
        source = (HERE / 'source.vive').read_text().replace(
            'state := flush_outcome(dirty);\n          match state {',
            'match flush_outcome(dirty) {')
        checked = self.checked(source)
        for core, _ in (Emitter(checked).program_export('run'), emit_shared(checked, 'run')):
            self.assertIn('match call flush_outcome ', core)

    def test_retained_error_and_wrong_payload_contracts_refuse(self):
        for mutation in ('retain-error', 'wrong-payload'):
            data = interface()
            if mutation == 'retain-error':
                proc = next(p for p in data['procedures'] if p['name'] == 'flush_outcome')
                proc['formals'][0]['err'] = True
            else:
                data['nominals'][-1]['alternatives'][-1]['payload'][0] = nominal('Dirty')
            with self.subTest(mutation=mutation), self.assertRaises(Diagnostic):
                self.checked(data=data)


if __name__ == '__main__':
    unittest.main()
