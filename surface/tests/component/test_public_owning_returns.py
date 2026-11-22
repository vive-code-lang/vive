"""Direct owning-return admission and independent boundary refusals."""
from contextlib import contextmanager
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools import context
from surface.tests.component.test_consuming_variant_source import HERE, interface
from surface.tests.component.test_consuming_variant_roles import formal, WORD

PACKET = Path(__file__).resolve().parents[1]/'modules/public-owning-returns'
spec = importlib.util.spec_from_file_location('public_owning_return_sources', PACKET/'sources.py')
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)


class PublicOwningReturns(unittest.TestCase):
    @contextmanager
    def checked(self, client, *, contract=sources.contracts.CONTRACT, data=None, extra=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources.contracts.materialize(root, client=client, contract=contract, extra=extra)
            provider = Provider.for_source(HERE/'provider.vive', interface() if data is None else data)
            yield load(root/'client.vive', provider)

    def forwarded(self, *, public=False):
        prefix = 'pub ' if public else ''
        text = sources.client_source('public-direct' if public else 'private-direct')
        return sources.contracts.replace_once(text, prefix+sources.DIRECT,
                                              prefix+'relay = w.flush_outcome();\n')

    def tagged_provider(self):
        # Synthetic declaration projection only; it qualifies no new native body.
        data = interface()
        tagged = deepcopy(next(p for p in data['procedures'] if p['name'] == 'flush_outcome'))
        tagged['name'] = 'flush_tagged'
        tagged['formals'].insert(1, formal('flag', WORD, (True, True, True)))
        data['procedures'].append(tagged)
        contract = sources.contracts.CONTRACT+(
            '\npub flush_tagged(take owner:Dirty,flag:Bool)->WriteState = flush_tagged;\n')
        return contract, data

    def test_original_checked_boundary_remains_accepted(self):
        with self.checked(sources.contracts.client_source()) as checked:
            self.assertEqual(checked.api('run')['functions']['run']['result'], 'client.Score')
            self.assertEqual(checked.observation['providers']['writer_contract.flush_outcome']['callee'],
                             'flush_outcome')

    def test_explicit_direct_returns_keep_closed_scalar_entry(self):
        for kind in sources.ACCEPTED:
            with self.subTest(candidate=kind), self.checked(sources.client_source(kind)) as checked:
                self.assertEqual(checked.api('run')['functions']['run']['result'], 'client.Score')
                self.assertNotIn('resources', checked.api('run'))
                for mode in ('inline','shared'):
                    core, mappings = export(checked, 'run', calls=mode)
                    self.assertIn('call flush_outcome ', core)
                    self.assertTrue(mappings)

    def test_public_relay_keeps_nominal_source_only_api_and_native_refusal(self):
        with self.checked(sources.client_source('public-direct')) as checked:
            api = checked.api('relay')
            self.assertEqual(api['functions'], {'relay':dict(
                parameters=[['owner','writer_contract.Dirty']],
                result='writer_contract.WriteState', surface_only=True, access={'owner':'take'})})
            self.assertEqual(api['domains'], {'writer_contract.Code':[0,63]})
            self.assertEqual(set(api['resources']), {'writer_contract.Clean',
                'writer_contract.Dirty','writer_contract.Uncertain'})
            for mode in ('inline','shared'):
                with self.subTest(mode=mode), self.assertRaises(Diagnostic) as caught:
                    export(checked, 'relay', calls=mode)
                self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_private_finalizers_retain_their_defining_contract(self):
        with self.checked(sources.client_source()) as checked:
            selected = context.describe(checked, 'relay', dependencies=True)
            for owner, finalizer in sources.contracts.FINALIZERS.items():
                self.assertEqual(selected['resources']['writer_contract.'+owner]['trap_finalizer'],
                                 'writer_contract.'+finalizer)

    def test_returns_require_exact_formals_and_owned_result_types(self):
        for row in sources.REFUSED:
            client, contract = sources.refused_source(row)
            with tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                sources.materialize(root, client=client, contract=contract)
                provider = Provider.for_source(HERE/'provider.vive', interface())
                with self.subTest(candidate=row['id']):
                    if row['id'] in {'record-extra', 'stored-carrier-return'}:
                        load(root/'client.vive', provider)
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(root/'client.vive', provider)
                    local_errors = {'two-owner-inputs': 'S_ARITY'}
                    expected = local_errors.get(row['id'], row['code'])
                    codes = (expected,) if isinstance(expected, str) else expected
                    self.assertIn(caught.exception.code, codes, str(caught.exception))

    def test_inferred_result_keeps_the_separate_resolved_refusal(self):
        row = next(r for r in sources.REFUSED if r['id'] == 'inferred-return')
        text, _ = sources.refused_source(row)
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(text):
                pass
        self.assertEqual((caught.exception.code, caught.exception.message),
                         ('S_UNSUPPORTED', 'an explicit return contract is required'))

    def test_private_incoming_sum_uses_its_separate_checked_profile(self):
        # Keep the original exclusion fixture as historical source. S-MODULE-015
        # now admits this exact private explicit consuming boundary.
        helper = sources.EXCLUDED['incoming-sum']
        with self.checked(sources.contracts.client_source()+'\n'+helper) as checked:
            self.assertEqual(checked.api('run')['functions']['run']['result'], 'client.Score')
        # S-MODULE-016 adds closed public Source use without a native owner ABI.
        public = helper.replace('drain(', 'pub drain(', 1)
        with self.checked(sources.contracts.client_source()+'\n'+public) as checked:
            self.assertTrue(checked.api('drain')['functions']['drain']['surface_only'])
            for mode in ('inline','shared'):
                with self.assertRaises(Diagnostic) as caught: export(checked,'drain',calls=mode)
                self.assertEqual(caught.exception.code,'S_ENTRY')

    def test_zero_binding_alias_preserves_explicit_contract_and_custody(self):
        expected = dict(parameters=[['owner','writer_contract.Dirty']],
                        result='writer_contract.WriteState',
                        surface_only=True, access={'owner':'take'})
        for public in (False, True):
            with self.subTest(public=public), self.checked(self.forwarded(public=public)) as checked:
                explicit_source = sources.client_source('public-direct' if public else 'private-direct')
                with self.checked(explicit_source) as explicit:
                    self.assertEqual(checked.api(), explicit.api())
                    self.assertEqual(checked.api('run'), explicit.api('run'))
                self.assertEqual(checked.functions['relay']['parameters'],
                                 [['owner','writer_contract.Dirty']])
                self.assertEqual(checked.functions['relay']['access'], {'owner':'take'})
                selected = context.describe(checked, 'relay', dependencies=True)
                self.assertEqual(selected['functions']['relay']['bound_literals'], [])
                for owner, finalizer in sources.contracts.FINALIZERS.items():
                    self.assertEqual(selected['resources']['writer_contract.'+owner]['trap_finalizer'],
                                     'writer_contract.'+finalizer)
                if public:
                    self.assertEqual(checked.api('relay')['functions'], {'relay':expected})
                for mode in ('inline','shared'):
                    core, mappings = export(checked, 'run', calls=mode)
                    self.assertIn('call flush_outcome ', core)
                    self.assertTrue(mappings)
                    with self.subTest(mode=mode), self.assertRaises(Diagnostic) as caught:
                        export(checked, 'relay', calls=mode)
                    self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_zero_binding_alias_copies_scalar_extra_without_binding_it(self):
        contract, data = self.tagged_provider()
        client = sources.contracts.client_source()+'\npub relay = w.flush_tagged();\n'
        with self.checked(client, contract=contract, data=data) as checked:
            self.assertEqual(checked.api('relay')['functions'], {'relay':dict(
                parameters=[['owner','writer_contract.Dirty'],['flag','Bool']],
                result='writer_contract.WriteState',surface_only=True,access={'owner':'take'})})

    def test_alias_can_bind_scalars_but_cannot_invent_an_owner(self):
        contract, data = self.tagged_provider()
        base = sources.contracts.client_source()+'\nshortcut = w.'
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(base+'flush_outcome(owner:0);', contract=contract, data=data):
                pass
        self.assertEqual(caught.exception.code, 'S_FORWARD')
        for target in ('flush_tagged(flag:true)', 'retry_known()', 'queue()'):
            with self.subTest(target=target), self.checked(base+target+';', contract=contract, data=data) as checked:
                self.assertIn('take', checked.functions['shortcut']['access'].values())

    def test_authored_and_transitive_aliases_preserve_taking_modes(self):
        contract = sources.contracts.CONTRACT+'''
pub helper(take owner:Dirty)->WriteState { return flush_outcome(owner); }
'''
        bridge = 'module bridge; import writer_contract as w; pub via = w.flush_outcome();\n'
        base = sources.contracts.client_source()
        cases = (
            (base+'\nshortcut = w.helper();\n', None),
            (sources.contracts.replace_once(base, 'module client;',
                 'module client; import bridge as b;')+'\nshortcut = b.via();\n',
             {'bridge.vive':bridge}),
        )
        for client, extra in cases:
            with self.subTest(extra=bool(extra)), self.checked(client, contract=contract, extra=extra) as checked:
                self.assertEqual(checked.functions['shortcut']['access'], {'owner':'take'})

    def test_owning_alias_cannot_expose_private_or_unbound_provider(self):
        for replacement, code in (
            ('flush_outcome(take owner:Dirty)->WriteState = flush_outcome;', 'S_VISIBILITY'),
            ('pub flush_outcome(take owner:Dirty)->WriteState;', 'S_LIBRARY'),
        ):
            contract = sources.contracts.replace_once(sources.contracts.CONTRACT,
                'pub flush_outcome(take owner:Dirty)->WriteState = flush_outcome;', replacement)
            with self.subTest(replacement=replacement), self.assertRaises(Diagnostic) as caught:
                with self.checked(self.forwarded(), contract=contract):
                    pass
            self.assertEqual(caught.exception.code, code)

    def test_zero_input_factory_alias_returns_the_mapped_owner_type(self):
        data = interface()
        factory = deepcopy(next(p for p in data['procedures'] if p['name'] == 'flush_outcome'))
        factory['name'] = 'make_state'
        factory['formals'] = factory['formals'][1:]
        data['procedures'].append(factory)
        contract = sources.contracts.CONTRACT+'\npub make_state()->WriteState = make_state;\n'
        with self.checked(sources.contracts.client_source()+'\nshortcut = w.make_state();\n',
                          contract=contract, data=data) as checked:
            self.assertEqual(checked.functions['shortcut']['result'], 'writer_contract.WriteState')

    def test_frozen_recipes_and_oracle_sources_remain_separate(self):
        # Materialize all future refusal recipes without asking the compiler to
        # define their expectations or counting current masking as qualification.
        for row in sources.REFUSED:
            with self.subTest(candidate=row['id']):
                client, contract = sources.refused_source(row)
                self.assertIn('w.flush_outcome(owner)', client)
                self.assertIn('module writer_contract;', contract)
                self.assertTrue(row['reason'])
        for name, _revision, count in sources.COHORTS:
            packet = json.loads((sources.PRIOR/name).read_text())
            self.assertEqual(len(packet['rows']), count)
        wire = json.loads((sources.PRIOR/'WIRE.json').read_text())
        self.assertEqual(tuple(row['words'][0] for row in wire['rows']), sources.WIRE_WORDS)
        self.assertEqual([row['cleanup'] for row in sources.TRANSFER],
                         ['writer_contract.drop_dirty', 'writer_contract.drop_dirty',
                          None, 'writer_contract.drop_uncertain'])
        self.assertEqual([row['flush'] for row in sources.TRANSFER], [0, 0, 1, 1])


if __name__ == '__main__':
    unittest.main()
