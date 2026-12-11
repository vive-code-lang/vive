"""Private package templates use the ordinary checked closed-instance path."""
import unittest

if __name__ == "__main__":
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

from surface.tests.fixtures.packages import ROOT, PackageCase, workspace

PACKET = ROOT / 'surface/tests/inference/private-numeric-generics'


class PrivateNumericTemplatePackages(PackageCase):
    def setup_package(self, root, source):
        (root / 'vive.toml').write_bytes((PACKET / 'package/vive.toml').read_bytes())
        (root / 'source.vive').write_text(source)

    def test_private_template_package_checks_and_runs_a_closed_entry(self):
        with workspace() as root:
            self.setup_package(root, (PACKET / 'candidate.vive').read_text())
            self.invoke(root, 'check', root)
            result = self.invoke(root, 'run', root, '--entry', 'generic_max.run_count', '--inputs', '0', '2')
            self.assertEqual(result, {'status': 'ok', 'result': 2})
            self.invoke(root, 'check', root)

    def test_header_local_type_and_conversion_binder_shadow_package_domain(self):
        with workspace() as root:
            self.setup_package(root, (PACKET / 'package/lexical-shadow.vive').read_text())
            self.invoke(root, 'check', root)
            for entry, value in [('run_count', '2'), ('run_byte', '255')]:
                result = self.invoke(root, 'run', root, '--entry', 'generic_max.' + entry, '--inputs', value)
                self.assertEqual(result, {'status': 'ok', 'result': int(value)})

    def test_public_all_T_definition_is_adopted_but_interface_stays_explicit(self):
        candidate = (PACKET / 'candidate.vive').read_text()
        with workspace() as root:
            self.setup_package(root, candidate.replace('max[T]', 'pub max[T]', 1))
            self.invoke(root, 'check', root)
            result = self.invoke(root, 'run', root, '--entry', 'generic_max.run_count', '--inputs', '0', '2')
            self.assertEqual(result, {'status': 'ok', 'result': 2})
        with workspace() as root:
            self.setup_package(root, candidate)
            (root / 'interface.vive').write_text('module generic_max; max[T](a:T,b:T)->T;')
            manifest = root / 'vive.toml'
            manifest.write_text(manifest.read_text().replace('name = "generic_max"',
                'name = "generic_max"\ninterface = "interface.vive"'))
            self.assertIn('S_UNSUPPORTED', self.invoke(root, 'check', root, expected=1))


if __name__ == '__main__':
    unittest.main()
