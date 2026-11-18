"""Maintained ordering is ordinary generic Source with exact caller contracts."""
from contextlib import contextmanager
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, load

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/stdlib/order'


class StandardOrder(unittest.TestCase):
    @contextmanager
    def client(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'std').mkdir()
            shutil.copy2(ROOT / 'surface/std/order.vive', root / 'std/order.vive')
            path = root / 'client.vive'
            path.write_bytes((PACKET / 'client.vive').read_bytes())
            yield path

    def test_zero_demand_library_has_exact_numeric_schemes(self):
        checked = load(ROOT / 'surface/std/order.vive')
        self.assertEqual(checked.functions, {})
        schemes = checked.api()['schemes']
        self.assertEqual(set(schemes), {'min', 'max', 'same', 'less', 'within'})
        for name, row in schemes.items():
            with self.subTest(name=name):
                self.assertEqual(row['type_parameters'], [['T', 'NumericDomain']])
                self.assertEqual(row['result'], 'T' if name in ('min', 'max') else 'Bool')

    def test_imported_schemes_keep_selected_application_contracts(self):
        with self.client() as path:
            checked = load(path)
            selected = checked.api('run_min')
            self.assertEqual(selected['functions'], {'run_min': {
                'parameters': [['a', 'order_client.Count'], ['b', 'order_client.Count']],
                'result': 'order_client.Count'}})
            self.assertEqual(selected['domains'], {'order_client.Count': [0, 9]})
            instances = [row for row in checked.functions.values() if 'template_instance' in row]
            self.assertTrue(instances)
            self.assertTrue(all(row['template_instance']['argument'] != 'Bool' for row in instances))

    def test_same_bounds_do_not_merge_private_nominals(self):
        with self.client() as path:
            source = path.read_text().replace('right:Secret := Secret(b)', 'right:Count := b')
            with self.assertRaises(Diagnostic) as caught:
                load(path, source=source)
            self.assertEqual(caught.exception.code, 'S_TYPE')


if __name__ == '__main__':
    unittest.main()
