"""Private result carriers checked through their Source signatures and Core declarations."""
from pathlib import Path
import re
import unittest

from surface.tests.component.test_collection_instances import provider
from surface.tests.native import Diagnostic, Provider, check, export
from surface.tests.owned_wrapper_cases import carrier, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-candidate'
SOURCE = (PACKET / 'source.vive').read_text()
ERRORS = ('Code', 'Meta', 'Bool')


def factories(order):
    helpers = []
    for err in order:
        literal = 'false' if err == 'Bool' else '0'
        helpers.append(f'fail_{err}()->Result[Bundle,{err}] {{ return Err({literal}); }}')
    return SOURCE + '\n' + '\n'.join(helpers)


class OwnedResults(unittest.TestCase):
    def test_checked_error_identity_and_public_api(self):
        model = check(factories(ERRORS), provider())
        for err in ERRORS:
            self.assertEqual(model.functions['fail_' + err]['result'], {'Result': ['Bundle', err]})
        self.assertEqual(model.api('run'), check(SOURCE, provider()).api('run'))

    def test_unknown_products_and_nonscalar_errors_refuse(self):
        for ok, err in [('Missing', 'Code'), ('Bundle', 'Numbers'), ('Bundle', 'Bundle'), ('Bundle', 'Missing')]:
            decl = f'bad()->Result[{ok},{err}] {{ return Err(0); }}'
            with self.subTest(ok=ok, err=err), self.assertRaises(Diagnostic):
                check(SOURCE + '\n' + decl, provider())

    def test_distinct_error_contracts_allocate_distinct_stable_carriers(self):
        layouts = []
        for order in (ERRORS, reversed(ERRORS)):
            model = check(factories(order), provider())
            core, _ = export(model, 'run', calls='shared')
            nominal = product(model)['coreName']
            names = re.findall(r'^private variant (\w+) = Ok \w+:' + re.escape(nominal) +
                               r' \| Err \w+:word$', core, re.MULTILINE)
            self.assertEqual(len(set(names)), len(ERRORS))
            layouts.append(set(names))
        self.assertEqual(*layouts)

    def test_collision_with_an_imported_nominal_cannot_reuse_its_identity(self):
        library = provider()
        model = check(SOURCE, library)
        core, _ = export(model, 'run')
        name = carrier(core, product(model)['coreName'])
        interface = dict(library.interface)
        interface['nominals'] = [*interface['nominals'], dict(name=name, params=[], hostOwned=False,
                                                             constructible=False, resource=True)]
        model = check(SOURCE, Provider(library.entry, interface))
        core, _ = export(model, 'run')
        self.assertNotEqual(carrier(core, product(model)['coreName']), name)
