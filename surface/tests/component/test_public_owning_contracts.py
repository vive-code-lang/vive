"""Independent public owning-contract expectations; execution has its own gate."""
from contextlib import contextmanager
from copy import deepcopy
import importlib.util
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component.test_consuming_variant_source import HERE, interface
from surface.tools import context

PACKET = Path(__file__).resolve().parents[1]/'modules/public-owning-contracts'
spec = importlib.util.spec_from_file_location('public_owning_sources', PACKET/'sources.py')
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)


class PublicOwningContracts(unittest.TestCase):
    @contextmanager
    def checked(self, data=None, entry='client.vive', **changes):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources.materialize(root, **changes)
            provider = Provider.for_source(HERE/'provider.vive', interface() if data is None else data)
            yield load(root/entry, provider), root, provider

    def refuse(self, codes, **changes):
        if isinstance(codes, str):
            codes = (codes,)
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(**changes):
                pass
        self.assertIn(caught.exception.code, codes, str(caught.exception))
        return caught.exception

    def test_public_operations_keep_exact_checked_targets_and_consumption(self):
        # Literal expectations come from the retained checked writer boundary,
        # independent of the Source binder's chosen plans.
        expected = {
            'open_writer': ([], [(False, True, False), (False, True, True)]),
            'queue': ([0, 1, 2], [(True, False, True), (True, True, True),
                (True, True, True), (False, True, False), (False, False, True)]),
            'flush_outcome': ([0], [(True, False, False), (False, True, False)]),
            'retry_known': ([0], [(True, False, True), (False, True, False),
                (False, False, True)]),
            'resolve': ([0], [(True, False, True), (False, True, False),
                (False, False, True)]),
            'close_clean': ([0], [(True, False, False), (False, True, True)]),
            'discard_dirty': ([0], [(True, False, False), (False, True, True)]),
            'release_unknown': ([0], [(True, False, False), (False, True, True)]),
        }
        with self.checked() as (checked, _, _):
            plans = checked.observation['providers']
            for name in sources.PUBLIC_OPERATIONS:
                with self.subTest(operation=name):
                    selected = plans['writer_contract.'+name]
                    self.assertEqual(selected['callee'], name)
                    self.assertEqual(selected['inputs'], expected[name][0])
                    self.assertEqual([(f['entry'], f['ok'], f['err'])
                                      for f in selected['formals']], expected[name][1])
            plan = plans['writer_contract.flush_outcome']
            self.assertEqual(plan['stored']['slot'], 1)
            self.assertEqual(plan['stored']['type'], 'WriteState')
            self.assertFalse(plan['stored']['copyable'])
            self.assertEqual([arm['name'] for arm in plan['stored']['arms']],
                             ['Cleaned', 'DirtyLeft', 'NoReceipt'])

    def test_client_api_is_scalar_while_private_finalizers_keep_contract_origin(self):
        with self.checked() as (checked, _, _):
            api = checked.api('run')
            self.assertEqual(api['functions'], {'run': dict(parameters=[
                ['a', 'writer_contract.Byte'], ['b', 'writer_contract.Byte'],
                ['should_resolve', 'Bool'], ['guard', 'client.Guard']], result='client.Score')})
            self.assertNotIn('resources', api)
            self.assertNotIn('sums', api)
            details = context.describe(checked, 'run', dependencies=True)
            for owner, finalizer in sources.FINALIZERS.items():
                self.assertEqual(details['resources']['writer_contract.'+owner]['trap_finalizer'],
                                 'writer_contract.'+finalizer)

    def test_contract_api_closes_public_payloads_and_marks_source_only_access(self):
        with self.checked(entry='writer_contract.vive') as (checked, _, _):
            api = checked.api('flush_outcome')
            self.assertEqual(api['functions'], {'flush_outcome': dict(
                parameters=[['owner', 'writer_contract.Dirty']],
                result='writer_contract.WriteState', surface_only=True, access={'owner': 'take'})})
            self.assertEqual(api['domains'], {'writer_contract.Code': [0, 63]})
            self.assertEqual(set(api['resources']), {'writer_contract.Clean',
                'writer_contract.Dirty', 'writer_contract.Uncertain'})
            self.assertEqual(api['sums']['writer_contract.WriteState'], [
                ['Cleaned', ['writer_contract.Clean']],
                ['DirtyLeft', ['writer_contract.Dirty', 'writer_contract.Code']],
                ['NoReceipt', ['writer_contract.Uncertain', 'writer_contract.Code']]])
            all_api = checked.api()
            self.assertEqual(set(all_api['functions']), set(sources.PUBLIC_OPERATIONS))
            self.assertNotIn('drop_clean', str(all_api))

    def test_owner_entries_stay_source_only_for_both_native_strategies(self):
        with self.checked(entry='writer_contract.vive') as (checked, _, _):
            for name in sources.PUBLIC_OPERATIONS:
                for mode in ('inline', 'shared'):
                    with self.subTest(name=name, mode=mode), self.assertRaises(Diagnostic) as caught:
                        export(checked, name, calls=mode)
                    self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_both_client_emitters_use_physical_calls_without_leaking_source_types(self):
        with self.checked() as (checked, _, _):
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertIn('call flush_outcome ', core)
                self.assertIn('call release_unknown ', core)
                self.assertNotIn(':writer_contract.Dirty', core)
                self.assertTrue(mapping)
                self.assertIn('client.vive', {row.get('source') for row in mapping})

    def test_zero_input_imported_sum_factory_cannot_rebind_owning_authority(self):
        data = interface()
        factory = deepcopy(next(p for p in data['procedures'] if p['name'] == 'flush_outcome'))
        factory['name'] = 'make_state'
        factory['formals'] = factory['formals'][1:]
        data['procedures'].append(factory)
        for declaration in ('make_state()->w.WriteState = make_state;',
                            'make_state()->w.WriteState;'):
            with self.subTest(declaration=declaration):
                error = self.refuse('S_VISIBILITY', data=data,
                                   client=sources.client_source()+'\n'+declaration+'\n')
                self.assertIn('writer_contract', error.message)

    def test_imported_owner_consuming_operation_cannot_be_rebound(self):
        self.refuse('S_VISIBILITY', client=sources.client_source()+'''
thief(take owner:w.Dirty)->w.WriteState = flush_outcome;
''')

    def test_incoming_sums_and_direct_returns_keep_explicit_contracts(self):
        # The prospective input helper settles every selected owner, so its
        # refusal cannot be justified by an intentionally missing cleanup.
        incoming = '''
drain(take state:w.WriteState)->Score {
  match state {
    Cleaned(clean) => { done := w.close_clean(clean); return 0; }
    DirtyLeft(dirty,code) => { done := w.discard_dirty(dirty); return 0; }
    NoReceipt(unknown,code) => { done := w.release_unknown(unknown); return 0; }
  }
}
'''
        returning = '''
delegate(take owner:w.Dirty)->w.WriteState { return w.flush_outcome(owner); }
'''
        inferred = '''
delegate(take owner:w.Dirty) { return w.flush_outcome(owner); }
'''
        forwarding = '\ndelegate = w.flush_outcome();\n'
        # The original first-profile forwarding refusal is retained in history;
        # its zero-binding direct provider form is now additive acceptance.
        for helper in (inferred,):
            with self.subTest(helper=helper):
                self.refuse('S_UNSUPPORTED', client=sources.client_source()+helper)
        # S-MODULE-014 separately admits this exact direct-return boundary.
        for helper in (incoming, returning, forwarding):
            with self.subTest(admitted=helper), self.checked(client=sources.client_source()+helper):
                pass

    def test_private_resource_domain_and_finalizer_are_not_public_authority(self):
        self.refuse('S_VISIBILITY', contract=sources.replace_once(
            sources.CONTRACT, 'pub domain Code =', 'domain Code ='))
        self.refuse(('S_VISIBILITY', 'S_UNSUPPORTED'), contract=sources.replace_once(
            sources.CONTRACT, 'pub resource Dirty using', 'resource Dirty using'))
        self.refuse('S_VISIBILITY', client=sources.client_source()+'''
steal(take owner:w.Clean)->Result[w.DoneValue,w.Code] { return w.drop_clean(owner); }
''')

    def test_wrong_missing_and_implicit_public_resource_finalizers_refuse(self):
        for before, after, codes in (
            ('pub resource Dirty using drop_dirty;', 'pub resource Dirty;', 'S_OPERATION'),
            ('pub resource Dirty using drop_dirty;', 'pub resource Dirty using absent;', 'S_NAME'),
            ('pub resource Dirty using drop_dirty;', 'pub resource Dirty using drop_clean;', ('S_RESOURCE', 'S_LIBRARY')),
            ('drop_dirty(take owner:Dirty)->Result[DoneValue,Code] = discard_dirty;',
             'drop_dirty(take owner:Dirty)->Result[DoneValue,Code];', 'S_RESOURCE'),
        ):
            with self.subTest(after=after):
                self.refuse(codes, contract=sources.replace_once(sources.CONTRACT, before, after))

    def test_provider_payload_fields_must_match_each_alternative(self):
        for payload in ('DirtyLeft(Dirty,Retry)', 'DirtyLeft(Dirty,Result[Code,Code])',
                        'DirtyLeft(Dirty,Clean)', 'DirtyLeft(Dirty,Code,Code)',
                        'DirtyLeft(Dirty,Metadata)'):
            with self.subTest(payload=payload):
                contract=sources.replace_once(sources.CONTRACT, 'DirtyLeft(Dirty,Code)', payload)
                code = 'S_LIBRARY' if payload in {'DirtyLeft(Dirty,Clean)', 'DirtyLeft(Dirty,Code,Code)'} else 'S_UNSUPPORTED'
                self.refuse(code, contract=contract+'\npub record Metadata { code:Code; }\n')

    def test_same_physical_owner_from_another_policy_module_is_not_local_payload(self):
        data=interface()
        other=deepcopy(next(p for p in data['procedures'] if p['name']=='discard_dirty'))
        other['name']='other_discard'
        data['procedures'].append(other)
        # Admit this separate ordinary public resource first. Its physical type
        # really is Dirty, so later rejection cannot hide behind a type mismatch.
        simple='module client; import outside; pub run(x:Bool)->Bool{return x;}'
        with self.checked(data=data, client=simple,
                          extra={'outside.vive':sources.OUTSIDE}) as (checked,_,_):
            self.assertEqual(checked.observation['owner_types']['outside.Other'], 'Dirty')
        contract=sources.replace_once(sources.CONTRACT, 'module writer_contract;',
            'module writer_contract; import outside as f;')
        contract=sources.replace_once(contract,'DirtyLeft(Dirty,Code)','DirtyLeft(f.Other,Code)')
        self.refuse(('S_VISIBILITY','S_UNSUPPORTED'), data=data, contract=contract,
                    extra={'outside.vive':sources.OUTSIDE})

    def test_missing_duplicate_settlement_and_post_take_reuse_are_rejected(self):
        self.refuse('S_RESOURCE', client=sources.replace_once(sources.client_source(),
            'match w.flush_outcome(dirty) {',
            'state := w.flush_outcome(dirty); duplicate := state; match state {'))
        original='Cleaned(empty) => { return finished(w.close_clean(empty),0,0); }'
        for changed in (
            'Cleaned(empty) => { return score(0,0,0,0); }',
            'Cleaned(empty) => { closed := w.close_clean(empty); return finished(w.close_clean(empty),0,0); }',
            'Cleaned(empty) => { closed := w.discard_dirty(dirty); return finished(w.close_clean(empty),0,0); }',
        ):
            with self.subTest(changed=changed):
                self.refuse('S_RESOURCE', client=sources.replace_once(sources.client_source(), original, changed))
        self.refuse('S_TYPE', client=sources.replace_once(sources.client_source(), original,
            'Cleaned(empty) => { return finished(w.discard_dirty(empty),0,0); }'))


if __name__ == '__main__':
    unittest.main()
