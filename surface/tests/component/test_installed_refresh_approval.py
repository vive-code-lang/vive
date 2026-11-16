"""External object approval controls; no captured compiler/worker/query runs."""
import base64
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
PUBLIC = 'surface/tests/context/installed-refresh/installation.py'
PRODUCER = '9d512f819433c0e798ecc391c69c4c21acd275db'


class InstalledRefreshApproval(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = subprocess.check_output(['git', 'show', PRODUCER + ':' + PUBLIC], cwd=ROOT)
        cls.producer = {'__name__': '_independently_pinned_refresh_producer'}
        exec(compile(raw, PUBLIC, 'exec', dont_inherit=True, optimize=sys.flags.optimize), cls.producer)

    def test_exact_map_keeps_bootstrap_outside_38_members(self):
        record, profile, _ = self.producer['approved'](ROOT)
        self.assertEqual(len(profile['members']), 38)
        self.assertEqual(sum(row['bytes'] for row in record['members']), 369899)
        self.assertEqual(sum(row['module'].startswith('surface.compiler') for row in profile['members']), 34)
        self.assertNotIn('surface.tools.captured_loader', [row['module'] for row in profile['members']])
        self.assertEqual(record['bootstrap']['bytes'], 9766)
        self.producer['verify_offered_profile'](ROOT, profile)

    def test_offered_manifest_cannot_authorize_its_own_changes(self):
        _, profile, _ = self.producer['approved'](ROOT)
        for name, change in [
            ('old-policy', lambda value: next(row for row in value['members'] if row['module'] == 'surface.tools.profile_data').__setitem__('blob', '0d31c2df86072238ad51b03369d315d7238dfad6')),
            ('old-compiler-member', lambda value: next(row for row in value['members'] if row['module'] == 'surface.compiler.modules').__setitem__('blob', '7424d57c541b777737726a9f50a50e368fbcb0c9')),
            ('package-int-is-not-bool', lambda value: value['members'][0].__setitem__('package', 1)),
            ('extra-namespace', lambda value: value['namespaces'].append('checkout')),
            ('different-entry', lambda value: value.__setitem__('entrypoint', 'surface.compiler.modules')),
            ('missing-member', lambda value: value['members'].pop()),
            ('tuple-namespaces', lambda value: value.__setitem__('namespaces', tuple(value['namespaces']))),
            ('tuple-members', lambda value: value.__setitem__('members', tuple(value['members']))),
        ]:
            offered = deepcopy(profile); change(offered)
            with self.subTest(cause=name), self.assertRaisesRegex(ValueError, 'external-member-approval'):
                self.producer['verify_offered_profile'](ROOT, offered)

    def test_returned_profile_is_not_a_persistent_approval_cache(self):
        _, offered, _ = self.producer['approved'](ROOT)
        offered['members'][0]['blob'] = '0' * 40
        _, fresh, _ = self.producer['approved'](ROOT)
        self.assertNotEqual(fresh, offered)
        self.producer['verify_offered_profile'](ROOT, fresh)

    def test_capture_matches_external_bytes_without_importing_members(self):
        before = {name for name in sys.modules if name == 'surface' or name.startswith('surface.')}
        with tempfile.TemporaryDirectory(prefix='vive-refresh-approval-') as directory:
            out, metadata = self.producer['capture'](ROOT, Path(directory))
            record = json.loads((out / 'approval.json').read_bytes())
            profile = json.loads((out / 'profile.json').read_bytes())
            bundle = json.loads((out / 'bundle.json').read_bytes())
            self.assertEqual(metadata['member_count'], 38)
            self.assertEqual(metadata['source_bytes'], 369899)
            self.assertEqual(metadata['installation'], self.producer['blob'](self.producer['canonical'](profile)))
            self.assertEqual([row['module'] for row in bundle['members']], [row['module'] for row in record['members']])
            for encoded, approved in zip(bundle['members'], record['members']):
                raw = base64.b64decode(encoded['source_b64'], validate=True)
                self.assertEqual((len(raw), self.producer['blob'](raw)), (approved['bytes'], approved['blob']))
            self.assertEqual(self.producer['blob']((out / 'captured_loader.py').read_bytes()), record['bootstrap']['blob'])
            frozen = {path.name: path.read_bytes() for path in out.iterdir()}
            with self.assertRaisesRegex(ValueError, 'fresh installation'):
                self.producer['capture'](ROOT, Path(directory))
            self.assertEqual(frozen, {path.name: path.read_bytes() for path in out.iterdir()})
        self.assertEqual(before, {name for name in sys.modules if name == 'surface' or name.startswith('surface.')})


if __name__ == '__main__':
    unittest.main()
