"""Frozen source identity/FIFO/module contracts; Core/native replay is separate."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load
from surface.tools.context import describe

HERE = Path(__file__).parents[1] / 'collections/direct'
ROOT = HERE.parents[3]
CONTRACT = json.loads((HERE / 'holdouts.json').read_text())


def provider(deque=False):
    parameter = {'kind': 'parameter', 'name': 'T'}
    owner = (dict(kind='nominal', name='Deque', arguments=[parameter]) if deque else
             dict(kind='buffer', element=parameter))
    def formal(name, ty, bits):
        return dict(name=name, ty=ty, loanFrom=None, **dict(zip(('entry', 'ok', 'err'), bits)))
    word = {'kind': 'word'}
    names = ('deque_init', 'deque_push_back', 'deque_pop_front', 'deque_drop') if deque else (
        'vector_init', 'vector_push', 'vector_pop', 'vector_drop')
    shapes = [
        [formal('vec', owner, (False, True, False)), formal('cap', word, (True, True, True))],
        [formal('vec', owner, (True, True, True)), formal('item', parameter, (True, False, True))],
        [formal('vec', owner, (True, True, True)), formal('item', parameter, (False, True, False))],
        [formal('vec', owner, (True, False, False))],
    ]
    data = dict(nominals=[dict(name='Deque', params=['T'], resource=True, hostOwned=False, constructible=False, fields=[])] if deque else [],
                procedures=[dict(name=name,params=['T'],keyParams=[],orderParams=[],formals=shape)
                            for name,shape in zip(names,shapes)])
    if not deque:
        nonterminal = deepcopy(data['procedures'][-1]); nonterminal['name'] = 'vector_release_empty'
        nonterminal['formals'][0]['err'] = True; data['procedures'].append(nonterminal)
    return Provider(ROOT / 'core/std' / ('owned_deque.vive' if deque else 'owned_vector.vive'), data)


class CollectionInstances(unittest.TestCase):
    def test_resource_interface_separates_module_calls_from_host_entries(self):
        sources = HERE.parent / 'opaque'
        bag = load(sources / 'bag.vive', provider())
        api = bag.api('release')
        self.assertEqual(api['resources'], ['bag.Numbers'])
        self.assertEqual(api['functions']['release']['access'], {'numbers': 'take'})
        with self.assertRaises(Diagnostic) as error:
            export(bag, 'release')
        self.assertEqual(error.exception.code, 'S_ENTRY')
        client = load(sources / 'probe.vive', provider())
        self.assertIn('run', client.api()['functions'])

    def test_equal_vector_representations_do_not_interchange_module_owners(self):
        sources = HERE.parent / 'opaque'
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            bag = (sources / 'bag.vive').read_text()
            (root / 'bag.vive').write_text(bag)
            (root / 'other.vive').write_text(bag.replace('module bag;', 'module other;'))
            client = (sources / 'probe.vive').read_text().replace(
                'import bag as v;', 'import bag as v;\nimport other as o;')
            (root / 'probe.vive').write_text(client.replace('v.push(numbers,', 'o.push(numbers,'))
            with self.assertRaises(Diagnostic) as error:
                load(root / 'probe.vive', provider())
            self.assertEqual(error.exception.code, 'S_TYPE')

    def test_only_defining_module_can_bind_an_opaque_representation(self):
        sources = HERE.parent / 'opaque'
        declarations = (
            'open(cap:v.Count) -> Result[v.Numbers,v.Refused] = vector_init[word];',
            'close(take n:v.Numbers) -> Result[v.Done,v.Done] = vector_drop[word];',
            'vector_push(edit n:v.Numbers, item:v.Item) -> Result[v.Done,v.Refused];',
        )
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            shutil.copy(sources / 'bag.vive', root)
            client = (sources / 'probe.vive').read_text()
            for declaration in declarations:
                with self.subTest(declaration=declaration):
                    (root / 'probe.vive').write_text(client + '\n' + declaration)
                    with self.assertRaises(Diagnostic) as error:
                        load(root / 'probe.vive', provider())
                    self.assertEqual(error.exception.code, 'S_VISIBILITY')
                    self.assertIn('bag.Numbers', str(error.exception))

    def test_canonical_grammar_accepts_the_frozen_sources(self):
        from scripts.spec_grammar import Grammar
        grammar = Grammar((ROOT/'surface/spec/grammar.ebnf').read_text())
        for file in ('candidate.surface.vive', 'identities.surface.vive', 'deque.surface.vive'):
            self.assertTrue(grammar.accepts((HERE/file).read_text()), file)

    def test_frozen_sources_emit_exact_closed_instances(self):
        for file, deque in [('candidate.surface.vive', False), ('identities.surface.vive', False),
                            ('deque.surface.vive', True)]:
            checked = load(HERE / file, provider(deque))
            physical = 'Deque<word>' if deque else 'buffer<word>'
            self.assertEqual({checked.observation['owner_types'][name] for name in checked.observation['resources']},
                             {physical})
            for strategy in ('inline', 'shared'):
                with self.subTest(file=file, strategy=strategy):
                    text, _ = export(checked, 'run', calls=strategy)
                    self.assertIn(':' + physical, text)
                    self.assertIn('call ' + ('deque_drop' if deque else 'vector_drop') + '<word> ', text)
                    for name in checked.observation['resources']:
                        self.assertNotIn(':' + name + ' ', text)

    def test_frozen_source_refusals(self):
        for case in CONTRACT['refusals']:
            source = (HERE / case['source']).read_text()
            self.assertIn(case['old'], source)
            with self.subTest(case=case['id']):
                with self.assertRaises(Diagnostic) as caught:
                    check(source.replace(case['old'], case['new']), provider())
                self.assertEqual(caught.exception.code, case['diagnostic'])

    def test_private_module_identity_survives_physical_erasure(self):
        checked = load(HERE / 'modules/entry.vive', provider())
        self.assertEqual(set(checked.observation['resources']), {'worker.Left', 'worker.Right', 'mirror.Left', 'mirror.Right'})
        self.assertEqual({checked.observation['owner_types'][name] for name in checked.observation['resources']}, {'buffer<word>'})
        for module in ('worker', 'mirror'):
            for owner in ('Left', 'Right'):
                finalizer = checked.functions[f'{module}.finish_{owner.lower()}']
                self.assertEqual(finalizer['parameters'], [['value', f'{module}.{owner}']])
                self.assertEqual(finalizer['access'], {'value': 'take'})
        for entry in CONTRACT['module_entries']:
            for strategy in ('inline', 'shared'):
                text, _ = export(checked, entry, calls=strategy)
                self.assertIn(':buffer<word>', text)
                self.assertNotIn('call worker.', text)
                self.assertNotIn('call mirror.', text)

    def test_frozen_module_refusals(self):
        for case in CONTRACT['module_refusals']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                target = Path(directory)
                for file in (HERE/'modules').glob('*.vive'): shutil.copy(file, target/file.name)
                file = target / Path(case['source']).name
                file.write_text(file.read_text().replace(case['old'], case['new']))
                with self.assertRaises(Diagnostic) as caught: load(target/'entry.vive', provider())
                self.assertEqual(caught.exception.code, case['diagnostic'])

    def test_finalizer_mapping_does_not_depend_on_declaration_order(self):
        source = (HERE/'identities.surface.vive').read_text()
        line = 'finish_right(take value:Right) -> Result[Done,Done] = vector_drop[word];'
        checked = check(source.replace(line, '') + '\n' + line, provider())
        self.assertEqual(checked.observation['owner_types']['Right'], 'buffer<word>')

    def test_context_preserves_selected_target_and_logical_resource(self):
        checked = check((HERE/'identities.surface.vive').read_text(), provider())
        packet = describe(checked, 'run')
        self.assertEqual(packet['functions']['open_left']['core_target'], 'vector_init[word]')
        self.assertEqual(packet['functions']['finish_left']['core_target'], 'vector_drop[word]')
        self.assertEqual(packet['resources']['Right']['trap_finalizer'], 'finish_right')

    def test_instance_call_must_match_finalizer_representation(self):
        data = provider(); broken = deepcopy(data.interface)
        broken['procedures'][0]['formals'][0]['ty'] = dict(kind='nominal',name='Other',arguments=[])
        broken['nominals'].append(dict(name='Other', params=[], resource=True, hostOwned=False, constructible=False, fields=[]))
        with self.assertRaisesRegex(Diagnostic, 'incorrect returned owner carrier|differs from the selected resource finalizer'):
            check((HERE/'identities.surface.vive').read_text(), Provider(data.entry, broken))


if __name__ == '__main__':
    unittest.main()
