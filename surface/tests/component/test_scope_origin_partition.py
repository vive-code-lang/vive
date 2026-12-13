"""The fallback expression and the consuming refusal handler have distinct sites."""
import json
import unittest

from surface.tests.fixtures.packages import workspace
from surface.tests.fixtures.scope_recovery import HISTORIES, PACKET, SOURCE, inspect, line_of, model, stage
from surface.tools.native_frontend import Diagnostic, request


class ScopeOriginPartition(unittest.TestCase):
    def test_fallback_rhs_has_a_live_owner_and_a_separate_close_site(self):
        oracle = json.loads((PACKET.parent / 'scope-origins/oracle.json').read_text())
        expected = next(r['expected'] for r in oracle['positives'] if r['id'] == 'before/worker/2')
        expression = inspect(SOURCE, line_of(SOURCE, 'Err(Code(work_code))'))
        handler = inspect(SOURCE, line_of(SOURCE, 'on fail invoke'))
        for site in expression:
            owners = [slot['sourceName'] for slot in site['slots'] if slot['name'] in site['owners']]
            self.assertEqual(owners, [owner['name'] for owner in expected['live']])
            self.assertIsNone(site['call'])
        self.assertEqual([s['call']['sourceName'] for s in handler if s['call']],
                         [duty['action'] for duty in expected['trap_duty']])

    def test_only_a_failed_read_evaluates_the_fallback_conversion(self):
        with workspace() as work:
            path, provider = stage(work, 'main')
            for row, expected in [
                ('R01-valid-upper-byte', dict(status='ok', result=dict(tag='Ok', payload=[63]))),
                ('R02-recover-zero-after-successful-close', dict(status='err', result=None)),
            ]:
                script = next(r['provider'] for r in HISTORIES if r['id'] == row)
                model(provider, script)
                actual = request('run', path=path, entry='fallback_trap', inputs=[64])
                self.assertEqual(actual['observation'], expected)

    def test_errors_point_to_the_actual_operand_in_an_unsaved_fallback(self):
        text = SOURCE.read_text().replace('Code(work_code)', 'Code(absent)')
        line = line_of(SOURCE, 'Err(Code(work_code))')
        column = text.splitlines()[line - 1].index('absent') + 1
        for operation in ('check', 'inspect'):
            with self.subTest(operation=operation), self.assertRaises(Diagnostic) as caught:
                request(operation, path=SOURCE, entry='run', source=text)
            error = caught.exception
            self.assertEqual((error.code, error.token.line, error.token.column), ('S_NAME', line, column))


if __name__ == '__main__':
    unittest.main()
