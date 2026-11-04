"""Resource-module contracts independent of the emitter and physical layout."""
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider

HERE = Path(__file__).parents[1] / 'collections/opaque'
BAG = (HERE/'bag.vive').read_text()
PROBE = (HERE/'probe.vive').read_text()
PEER = HERE/'peer/fixture'


class OpaqueModules(unittest.TestCase):
    def check(self, library=BAG, client=PROBE, *, extra=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root/'bag.vive').write_text(library)
            (root/'probe.vive').write_text(client)
            for name, source in (extra or {}).items():
                (root/name).write_text(source)
            return load(root/'probe.vive', provider())

    def refused(self, library, client, code, fragment=None, **kwargs):
        with self.assertRaises(Diagnostic) as caught:
            self.check(library, client, **kwargs)
        self.assertEqual(caught.exception.code, code)
        if fragment:
            self.assertIn(fragment, caught.exception.message)

    def test_aliases_keep_identity_but_another_module_does_not(self):
        alias = PROBE.replace('import bag as v;', 'import bag as v; import bag as second;')
        alias = alias.replace('v.push(numbers,', 'second.push(numbers,')
        checked = self.check(client=alias)
        self.assertEqual(set(checked.resources), {'bag.Numbers'})
        other = alias.replace('import bag as second;', 'import other as second;')
        self.refused(BAG, other, 'S_TYPE', 'other.Numbers',
                     extra={'other.vive': BAG.replace('module bag;', 'module other;')})

    def test_public_type_requires_a_real_terminal_finalizer(self):
        self.refused(BAG.replace(' = vector_drop[word]', ''), PROBE,
                     'S_RESOURCE', 'explicit checked finalizer')
        self.refused(BAG.replace('vector_drop[word]', 'vector_release_empty[word]'),
                     PROBE, 'S_LIBRARY', 'both exits')
        self.refused(BAG.replace('pub resource', 'resource'), PROBE,
                     'S_VISIBILITY', 'private resource')

    def test_public_resource_api_is_not_a_host_transport_grant(self):
        checked = load(PEER/'bag.vive', provider())
        api = checked.api()
        self.assertEqual(api['resources'], ['bag.Numbers'])
        self.assertEqual(set(api['functions']), {'acquire', 'push', 'pop', 'release'})
        self.assertNotIn('buffer', str(api))
        self.assertNotIn('vector_drop', str(api))
        for name, mode in [('acquire', None), ('push', 'edit'), ('pop', 'edit'), ('release', 'take')]:
            with self.subTest(operation=name):
                operation = api['functions'][name]
                self.assertTrue(operation['surface_only'])
                self.assertEqual(operation.get('access', {}), {} if mode is None else {'numbers': mode})
                for emit in (lambda: Emitter(checked).program_export(name),
                             lambda: emit_shared(checked, name)):
                    with self.assertRaises(Diagnostic) as caught:
                        emit()
                    self.assertEqual(caught.exception.code, 'S_ENTRY')
        self.assertNotIn('resources', self.check().api())

    def test_private_finalizer_remains_available_only_to_generated_cleanup(self):
        library = BAG.replace('using release;', 'using discard;')
        library += '\ndiscard(take numbers:Numbers) -> Result[Done,Done] = vector_drop[word];\n'
        checked = self.check(library)
        self.assertEqual(checked.resources['bag.Numbers'].text, 'bag.discard')
        self.refused(library, PROBE.replace('v.release(numbers)', 'v.discard(numbers)'),
                     'S_VISIBILITY', 'private')

    def test_foreign_resource_bindings_cannot_recover_private_authority(self):
        declarations = (
            'forge(cap:v.Count)->Result[v.Numbers,v.Refused] = vector_init[word];',
            'finish(take n:v.Numbers)->Result[v.Done,v.Done] = vector_drop[word];',
            'alter(edit n:v.Numbers, item:v.Item)->Result[v.Done,v.Refused] = vector_push[word];',
            'vector_push(edit n:v.Numbers, item:v.Item)->Result[v.Done,v.Refused];',
        )
        for public in ('', 'pub '):
            for declaration in declarations:
                with self.subTest(declaration=public+declaration):
                    self.refused(BAG, PROBE+'\n'+public+declaration,
                                 'S_VISIBILITY', 'only bag may bind')

    def test_private_constructor_counterexample_rejects_at_the_forged_binding(self):
        with self.assertRaises(Diagnostic) as caught:
            load(HERE/'forgery/consumer.vive', provider())
        self.assertEqual(caught.exception.code, 'S_VISIBILITY')
        self.assertIn('only bag may bind', caught.exception.message)
        self.assertEqual(caught.exception.token.text, 'forge')

    def test_custody_is_required_on_every_ordinary_exit(self):
        leak = '''module probe; import bag as v;
pub run(cap:v.Count)->v.Item {
    match v.acquire(cap) { Err(_) => { return 0; } Ok(numbers) => { return 0; } }
}'''
        self.refused(BAG, leak, 'S_RESOURCE', 'consume the live owner')
        double = PROBE.replace('if popped { return Observed(value); }',
            'match v.release(numbers) { Ok(_) => {} Err(_) => {} } '
            'if popped { return Observed(value); }')
        self.refused(BAG, double, 'S_RESOURCE', 'already consumed')

    def test_no_resource_constructor_or_scalar_provider_exposure(self):
        cast = PROBE.replace('value:v.Item := 0;', 'fake := v.Numbers(0); value:v.Item := 0;')
        self.refused(BAG, cast, 'S_NAME', 'function')
        self.refused(BAG+'\npub scalar(value:Item)->Result[Item,Refused] = absent[word];\n',
                     PROBE, 'S_LIBRARY', 'must remain private')

    def test_unchanged_independent_client_checks_with_private_finalizer(self):
        checked = load(PEER/'larger_roundtrip.vive', provider())
        self.assertEqual(checked.resources['bag.Numbers'].text, 'bag.discard')
        self.assertEqual(checked.functions['roundtrip'].modes, {'owner': 'edit'})
        for source, _ in (Emitter(checked).program_export('larger'), emit_shared(checked, 'larger')):
            self.assertIn(':buffer<word>', source)
        self.assertNotIn('resources', checked.api('larger'))

    def test_public_edit_wrapper_preserves_private_cleanup_contract(self):
        checked = load(HERE/'guarded/application.vive', provider())
        self.assertEqual(checked.functions['checks.inspect'].modes, {'numbers': 'edit'})
        self.assertEqual(checked.resources['bag.Numbers'].text, 'bag.discard')
        for emit in (lambda: Emitter(checked).program_export('run'),
                     lambda: emit_shared(checked, 'run')):
            source, _ = emit()
            self.assertIn('call vector_drop<word>', source)


if __name__ == '__main__':
    unittest.main()
