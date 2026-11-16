"""Linked partition regressions; independent behavior lives in the sibling suite."""
import json
import unittest

from surface.tests.native import Diagnostic, Provider, check
from surface.tests.structured_support import project, resource_finalizer
from surface.tests.component import test_count_opaque_modules as oracle


class CountModuleAuthority(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        oracle.CountOpaqueModules.setUpClass()
        cls.interface = oracle.CountOpaqueModules.interface
        cls.cases = json.loads((oracle.PACKET / 'CASES.json').read_text())

    def files(self):
        return oracle.fixture(self.cases['accepted'][0], self.cases)

    def test_owner_mode_alias_and_private_declarations_come_from_source(self):
        files = self.files()
        library = Provider.for_source(oracle.ROOT / 'core/std/owned_vector.vive', self.interface)
        checked = project(files, library)
        self.assertEqual(checked.functions['bag.fill']['access'], {'numbers': 'edit'})
        self.assertEqual(resource_finalizer(checked, 'bag.Numbers'), 'bag.discard')
        for name, old, new in [
            ('bag.vive', 'fill(edit ', 'fill(take '),
            ('bag.vive', 'pub fill(', 'fill('),
            ('bag.vive', 'module bag;', 'module bag; import bag as cycle;'),
            ('source.vive', 'import bag as ', 'import absent as '),
        ]:
            with self.subTest(module=name, edit=old):
                self.assertIn(old, files[name])
                changed = {**files, name: files[name].replace(old, new, 1)}
                with self.assertRaises(Diagnostic):
                    project(changed, library)

    def test_standalone_source_without_count_admits(self):
        checked = check('module plain; pub run()->Bool { return true; }')
        self.assertEqual(checked.functions['run']['result'], 'Bool')


if __name__ == '__main__':
    unittest.main()
