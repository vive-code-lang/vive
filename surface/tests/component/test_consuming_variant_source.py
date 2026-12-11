"""Synthetic declaration controls; Core/native qualification runs separately."""
import json
import re
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load
from surface.tests.component.test_consuming_variant_roles import formal, nominal, WORD

HERE = Path(__file__).parents[1] / 'resources/buffered-writer/uncertainty'


def interface():
    declarations = [dict(name=n, params=[], resource=True, hostOwned=False,
                         constructible=False, anchor=None, fields=[])
                    for n in ('Clean', 'Dirty', 'Uncertain')]
    declarations.append(dict(name='WriteState', params=[], hostOwned=False, constructible=False, alternatives=[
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
        return check(source or (HERE / 'source.vive').read_text(),
                       Provider.for_source(HERE.parent / 'provider.vive', data or interface()))

    def test_stored_consumed_variant_and_both_emitters(self):
        checked = self.checked()
        self.assertEqual(checked.functions['flush_outcome']['access'], {'owner': 'take'})
        for core, _ in (export(checked, 'run'), export(checked, 'run', calls='shared')):
            self.assertIn('call flush_outcome ', core)
            self.assertIn('NoReceipt', core)
            self.assertIn('release_unknown', core)

    def test_conflicting_carriers_identify_the_second_prototype(self):
        data = interface()
        state = next(n for n in data['nominals'] if n['name'] == 'WriteState')
        data['nominals'].append(dict(state, name='Alternate'))
        flush = next(p for p in data['procedures'] if p['name'] == 'flush_outcome')
        formals = [f if f['entry'] else dict(f, ty=nominal('Alternate')) for f in flush['formals']]
        data['procedures'].append(dict(flush, name='other_flush', formals=formals))
        source = (HERE / 'source.vive').read_text() + '\nother_flush(take owner:Dirty)->WriteState;'
        with self.assertRaisesRegex(Diagnostic, 'WriteState.*Alternate') as caught:
            self.checked(source, data)
        self.assertEqual((caught.exception.code, caught.exception.token.text), ('S_LIBRARY', 'other_flush'))

    def test_frozen_source_refusals(self):
        source = (HERE / 'source.vive').read_text()
        for case in json.loads((HERE / 'ACTORS.json').read_text())['refusals']:
            if 'replace' not in case:
                continue
            self.assertIn(case['replace'], source)
            changed = source.replace(case['replace'], case['with'])
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic):
                self.checked(changed)

    def test_private_module_adapter_adopts_the_consumed_input_profile(self):
        library = Provider.for_source(HERE.parent / 'provider.vive', interface())
        # Put the same accepted declarations in an actual imported module. Keep the
        # root independent of its private resource/outcome types.
        source = (HERE / 'source.vive').read_text()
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
        source = (HERE / 'source.vive').read_text().replace(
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
