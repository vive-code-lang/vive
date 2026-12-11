"""Synthetic declaration controls; Core/native qualification runs separately."""
import json
import re
from pathlib import Path
import tempfile
import unittest

from surface.tests.fixtures.frames import nominal
from surface.tests.fixtures.writer import UNCERTAINTY, writer_interface
from surface.tests.native import Diagnostic, Provider, check, export, load


class ConsumingVariantSource(unittest.TestCase):
    def checked(self, source=None, data=None):
        return check(source or (UNCERTAINTY / 'source.vive').read_text(),
                       Provider.for_source(UNCERTAINTY.parent / 'provider.vive', data or writer_interface()))

    def test_stored_consumed_variant_and_both_emitters(self):
        checked = self.checked()
        self.assertEqual(checked.functions['flush_outcome']['access'], {'owner': 'take'})
        for core, _ in (export(checked, 'run'), export(checked, 'run', calls='shared')):
            self.assertIn('call flush_outcome ', core)
            self.assertIn('NoReceipt', core)
            self.assertIn('release_unknown', core)

    def test_conflicting_carriers_identify_the_second_prototype(self):
        data = writer_interface()
        state = next(n for n in data['nominals'] if n['name'] == 'WriteState')
        data['nominals'].append(dict(state, name='Alternate'))
        flush = next(p for p in data['procedures'] if p['name'] == 'flush_outcome')
        formals = [f if f['entry'] else dict(f, ty=nominal('Alternate')) for f in flush['formals']]
        data['procedures'].append(dict(flush, name='other_flush', formals=formals))
        source = (UNCERTAINTY / 'source.vive').read_text() + '\nother_flush(take owner:Dirty)->WriteState;'
        with self.assertRaisesRegex(Diagnostic, 'WriteState.*Alternate') as caught:
            self.checked(source, data)
        self.assertEqual((caught.exception.code, caught.exception.token.text), ('S_LIBRARY', 'other_flush'))

    def test_frozen_source_refusals(self):
        source = (UNCERTAINTY / 'source.vive').read_text()
        for case in json.loads((UNCERTAINTY / 'ACTORS.json').read_text())['refusals']:
            if 'replace' not in case:
                continue
            self.assertIn(case['replace'], source)
            changed = source.replace(case['replace'], case['with'])
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic):
                self.checked(changed)

    def test_private_module_adapter_adopts_the_consumed_input_profile(self):
        library = Provider.for_source(UNCERTAINTY.parent / 'provider.vive', writer_interface())
        # Put the same accepted declarations in an actual imported module. Keep the
        # root independent of its private resource/outcome types.
        source = (UNCERTAINTY / 'source.vive').read_text()
        source = source.replace('module writer_uncertainty_candidate;', 'module worker;')
        source = source.replace('pub run(', 'run(')
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'worker.vive').write_text(source)
            entry = root / 'client.vive'
            entry.write_text('module client; import worker; pub run(x:Bool)->Bool {return x;}')
            # The earlier scalar-payload refusal is retained at its original
            # revision. S-MODULE-012 now adopts private module-local carriers;
            # the public owning-contract neighbors remain separately refused.
            checked = load(entry, library)
            self.assertEqual(checked.api('run')['functions']['run']['result'], 'Bool')
            self.assertIn('worker.flush_outcome', checked.observation['providers'])

    def test_immediate_selection_uses_same_consumed_frame(self):
        source = (UNCERTAINTY / 'source.vive').read_text().replace(
            'state := flush_outcome(dirty);\n          match state {',
            'match flush_outcome(dirty) {')
        checked = self.checked(source)
        for core, _ in (export(checked, 'run'), export(checked, 'run', calls='shared')):
            # The native emitter may materialize the variant before matching it.
            # In either form the match must consume the provider's output.
            call, = re.findall(r'(?m)^\s*(?:match )?call flush_outcome [^\n]+', core)
            if call.lstrip().startswith('match call'):
                match = call
            else:
                output = call.split(' -> ', 1)[0].split()[-1]
                match, = re.findall(r'(?m)^\s*match ' + re.escape(output) + r' [^\n]+', core)
            for constructor in ('Cleaned', 'DirtyLeft', 'NoReceipt'):
                self.assertIn(constructor, match)

    def test_retained_error_and_wrong_payload_contracts_refuse(self):
        for mutation in ('retain-error', 'wrong-payload'):
            data = writer_interface()
            if mutation == 'retain-error':
                proc = next(p for p in data['procedures'] if p['name'] == 'flush_outcome')
                proc['formals'][0]['err'] = True
            else:
                data['nominals'][-1]['alternatives'][-1]['payload'][0] = nominal('Dirty')
            with self.subTest(mutation=mutation), self.assertRaises(Diagnostic):
                self.checked(data=data)


if __name__ == '__main__':
    unittest.main()
