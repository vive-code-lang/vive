"""Independent module privacy/custody controls; runtime is a separate gate."""
from contextlib import contextmanager
from copy import deepcopy
import importlib.util
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component.test_consuming_variant_source import HERE, interface
from surface.tools import context

PACKET = Path(__file__).resolve().parents[1]/'modules/private-owning-variants'
spec = importlib.util.spec_from_file_location('private_owning_sources', PACKET/'sources.py')
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)


class PrivateOwningModules(unittest.TestCase):
    @contextmanager
    def checked(self, data=None, **changes):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = sources.materialize(root, **changes)
            provider = Provider.for_source(HERE/'provider.vive', interface() if data is None else data)
            yield load(entry, provider), root, provider

    def refuse(self, codes, **changes):
        if isinstance(codes, str):
            codes = (codes,)
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(**changes):
                pass
        self.assertIn(caught.exception.code, codes, str(caught.exception))
        return caught.exception

    def test_private_owner_plans_and_finalizers_keep_their_defining_module(self):
        with self.checked() as (checked, _, _):
            self.assertEqual(set(checked.observation['resources']),
                             {'worker.Clean', 'worker.Dirty', 'worker.Uncertain'})
            plan = checked.observation['providers']['worker.flush_outcome']
            self.assertEqual(plan['callee'], 'flush_outcome')
            self.assertEqual(plan['inputs'], [0])
            self.assertEqual(plan['stored']['slot'], 1)
            self.assertEqual(plan['stored']['type'], 'WriteState')
            self.assertFalse(plan['stored']['copyable'])
            self.assertEqual([(f['entry'], f['ok'], f['err']) for f in plan['formals']],
                             [(True, False, False), (False, True, False)])
            self.assertEqual([a['name'] for a in plan['stored']['arms']],
                             ['Cleaned', 'DirtyLeft', 'NoReceipt'])
            details = context.describe(checked, 'worker.run', dependencies=True)
            for owner, finalizer in [('Clean', 'close_clean'), ('Dirty', 'discard_dirty'),
                                     ('Uncertain', 'release_unknown')]:
                self.assertEqual(details['resources']['worker.'+owner]['trap_finalizer'],
                                 'worker.'+finalizer)

    def test_client_api_exposes_only_the_scalar_boundary(self):
        with self.checked() as (checked, _, _):
            api = checked.api('run')
            self.assertEqual(api['functions'], {'run': dict(parameters=[
                ['a', 'worker.Byte'], ['b', 'worker.Byte'],
                ['should_resolve', 'Bool'], ['guard', 'worker.Guard']], result='worker.Score')})
            self.assertEqual(api['domains'], {'worker.Byte': [0, 255],
                'worker.Guard': [0, 1], 'worker.Score': [0, 4194303]})
            self.assertNotIn('resources', api)
            self.assertNotIn('sums', api)
            self.assertNotIn('worker.flush_outcome', api['functions'])
            self.assertNotIn('surface_only', api['functions']['run'])

    def test_both_explicit_emitters_use_checked_physical_targets(self):
        with self.checked() as (checked, _, _):
            for mode in ('inline', 'shared'):
                with self.subTest(mode=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertIn('call flush_outcome ', core)
                    self.assertIn('call release_unknown ', core)
                    self.assertNotIn('call worker.flush_outcome ', core)
                    self.assertNotIn(':worker.Dirty', core)
                    self.assertTrue(mapping)
                    self.assertIn('worker.vive', {row.get('source') for row in mapping})

    def test_public_owning_sum_and_private_type_leaks_stay_refused(self):
        worker = sources.worker_source()
        # Public owning contracts now have their own profile; exposing this
        # still-private payload is diagnosed by ordinary visibility closure.
        self.refuse('S_VISIBILITY', worker=sources.replace_once(
            worker, 'sum WriteState {', 'pub sum WriteState {'))
        self.refuse('S_VISIBILITY', worker=worker+'''
pub expose()->WriteState { return flush_outcome(0); }
''')
        self.refuse('S_VISIBILITY', client=sources.CLIENT+'''
flush_outcome(take owner:w.Dirty)->w.WriteState;
''')

    def test_two_owners_or_excess_scalar_fields_stay_refused(self):
        worker = sources.worker_source()
        for before, after in [('Cleaned(Clean)', 'Cleaned(Clean,Dirty)'),
                              ('DirtyLeft(Dirty,Code)', 'DirtyLeft(Dirty,Code,Code)')]:
            with self.subTest(after=after):
                self.refuse('S_UNSUPPORTED', worker=sources.replace_once(worker, before, after))

    def test_nested_sum_and_result_fields_stay_refused(self):
        worker = sources.worker_source()
        for after in ('DirtyLeft(Dirty,Retry)', 'DirtyLeft(Dirty,Result[Code,Code])'):
            with self.subTest(after=after):
                self.refuse('S_UNSUPPORTED', worker=sources.replace_once(
                    worker, 'DirtyLeft(Dirty,Code)', after))

    def test_copyable_record_beside_owner_does_not_become_scalar_metadata(self):
        worker = sources.worker_source()+'\nrecord Metadata { code:Code; }\n'
        self.refuse('S_UNSUPPORTED', worker=sources.replace_once(worker,
            'DirtyLeft(Dirty,Code)', 'DirtyLeft(Dirty,Metadata)'))

    def test_resource_payload_must_be_private_and_local(self):
        worker = sources.worker_source()
        foreign = sources.replace_once(worker, 'module worker;',
                                       'module worker; import outside as f;')
        foreign = sources.replace_once(foreign, 'DirtyLeft(Dirty,Code)',
                                       'DirtyLeft(f.Other,Code)')
        self.refuse('S_UNSUPPORTED', worker=foreign, extra={'outside.vive': sources.OUTSIDE})
        public = sources.replace_once(worker, 'resource Dirty using discard_dirty;',
                                      'pub resource Dirty using discard_dirty;')
        # A public resource's ordinary finalizer must itself be an explicit
        # checked target. Either the resource contract or the private-sum gate
        # may diagnose this unsupported public-carrier neighbor first.
        self.refuse(('S_RESOURCE', 'S_UNSUPPORTED'), worker=public)
        public = sources.replace_once(public,
            'discard_dirty(take owner:Dirty) -> Result[DoneValue,Code];',
            'discard_dirty(take owner:Dirty) -> Result[DoneValue,Code] = discard_dirty;')
        # Even a public resource with its required explicit checked finalizer
        # is outside this PRIVATE-local-carrier sum profile.
        self.refuse('S_UNSUPPORTED', worker=public)

    def test_identical_physical_carrier_does_not_import_a_different_owner_policy(self):
        data = interface()
        alternate = deepcopy(next(p for p in data['procedures'] if p['name'] == 'discard_dirty'))
        alternate['name'] = 'other_discard'
        data['procedures'].append(alternate)
        outside = sources.OUTSIDE.replace('= close_clean;', '= other_discard;')
        # The separate public resource contract is itself already admissible.
        # It maps to the SAME physical Dirty carrier with another Source owner
        # and finalizer, so an eventual refusal cannot rely on carrier mismatch.
        client = 'module client; import outside; pub run(x:Bool)->Bool{return x;}'
        with self.checked(data=data, client=client,
                          extra={'outside.vive': outside}) as (checked, _, _):
            self.assertEqual(checked.observation['owner_types']['outside.Other'], 'Dirty')
            self.assertEqual(checked.observation['providers']['outside.close']['callee'],
                             'other_discard')
        worker = sources.replace_once(sources.worker_source(), 'module worker;',
                                       'module worker; import outside as f;')
        worker = sources.replace_once(worker, 'DirtyLeft(Dirty,Code)',
                                       'DirtyLeft(f.Other,Code)')
        self.refuse('S_UNSUPPORTED', data=data, worker=worker,
                    extra={'outside.vive': outside})

    def test_pending_missing_and_wrong_phase_finalizers_stay_refused(self):
        worker = sources.worker_source()
        self.refuse('S_OPERATION', worker=sources.replace_once(
            worker, 'resource Dirty using discard_dirty;', 'resource Dirty;'))
        self.refuse('S_NAME', worker=sources.replace_once(
            worker, 'resource Dirty using discard_dirty;', 'resource Dirty using absent;'))
        self.refuse(('S_RESOURCE', 'S_LIBRARY'), worker=sources.replace_once(
            worker, 'resource Dirty using discard_dirty;', 'resource Dirty using close_clean;'))

    def test_missing_duplicate_settlement_and_post_take_reuse_stay_refused(self):
        worker = sources.worker_source()
        original = 'Cleaned(empty) => { return finished(close_clean(empty),0,0); }'
        for changed in (
            'Cleaned(empty) => { return score(0,0,0,0); }',
            'Cleaned(empty) => { done := close_clean(empty); return finished(close_clean(empty),0,0); }',
            'Cleaned(empty) => { done := discard_dirty(dirty); return finished(close_clean(empty),0,0); }',
        ):
            with self.subTest(changed=changed):
                self.refuse('S_RESOURCE', worker=sources.replace_once(worker, original, changed))

    def test_nominal_phase_and_scalar_public_prototype_refusals_remain(self):
        worker = sources.worker_source()
        self.refuse('S_TYPE', worker=sources.replace_once(worker,
            'Cleaned(empty) => { return finished(close_clean(empty),0,0); }',
            'Cleaned(empty) => { return finished(discard_dirty(empty),0,0); }'))
        self.refuse('S_LIBRARY', worker=worker+'''
pub extra(a:Byte)->Result[Byte,Code];
''')

    def test_existing_public_owner_helper_has_no_native_owner_entry(self):
        worker = '''module worker;
pub domain Done=0..0;
pub domain Code=0..63;
pub resource Clean using close;
close(take owner:Clean)->Result[Done,Code] = close_clean;
pub finish(take owner:Clean)->Result[Done,Code] { return close(owner); }
'''
        with self.checked(worker=worker,
                          client='module client; import worker; pub run(x:Bool)->Bool{return x;}') as (_, root, provider):
            public = load(root/'worker.vive', provider)
            self.assertTrue(public.api('finish')['functions']['finish']['surface_only'])
            for mode in ('inline', 'shared'):
                with self.assertRaises(Diagnostic) as caught:
                    export(public, 'finish', calls=mode)
                self.assertEqual(caught.exception.code, 'S_ENTRY')


if __name__ == '__main__':
    unittest.main()
