"""Separate nominal records in an imported mixed case."""
from pathlib import Path
import unittest

from surface.tests.records.checked import replay
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'records/outcomes/mixed/public'
CLIENT = HERE / 'observe.vive'
PROVIDER = HERE / 'messages.vive'


class PublicMixedRecordOutcomes(unittest.TestCase):
    def test_imported_matching_and_reassignment(self):
        replay(self, CLIENT, {'CASES.json': {'P01-public-mixed-source': 'run'}})

    def test_public_constructor_and_echo_use_logical_payloads(self):
        reply = dict(tag='Trio', payload=[dict(left=2, ready=False), 1, dict(left=5, ready=True)])
        for entry, args in [('make', [7, False]), ('retain', [reply])]:
            result = request('run', path=PROVIDER, entry=entry, inputs=args)
            self.assertEqual(result['observation'], dict(status='ok', result=reply))
        reply['payload'][2]['left'] = 8
        with self.assertRaisesRegex(Diagnostic, r'Trio\[2\].left'):
            request('run', path=PROVIDER, entry='retain', inputs=[reply])
        api = request('api', path=PROVIDER, entry='retain')
        self.assertEqual(set(api['domains']), {'Small', 'Mark', 'Code'})

    def test_only_public_members_and_declared_fields_cross_modules(self):
        sources = [
            ('Right', 'pub fn swap(a:Left, b:Right):Reply => Compared(b, a)'),
            ('narrow', 'pub fn secret(n:Wide):Wide => Wide(m.narrow(n)?)'),
            ('3 fields', 'pub fn pack():Reply => Produced(1, 3, false, true)'),
        ]
        for reason, declaration in sources:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=CLIENT, source='import "messages.vive" as m (Wide, Reply, Left, Right)\n'
                        + declaration + '\n')
        broken = CLIENT.read_text().replace('Produced(prefix, pair, tail)', 'Produced(prefix, item, ready, tail)')
        with self.assertRaisesRegex(Diagnostic, 'field'):
            request('check', path=CLIENT, source=broken)
