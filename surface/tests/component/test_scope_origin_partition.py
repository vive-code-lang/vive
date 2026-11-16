"""An authored fallback expression and its owner's cleanup have distinct sites."""
from surface.tests.component.test_scope_origins import ORACLE, _SourceFixture, site_ref
from surface.tests.native import Diagnostic, parse, request


class ScopeOriginPartition(_SourceFixture):
    def test_fallback_rhs_stays_authored_while_the_owner_has_a_cleanup_duty(self):
        source = self.source()
        worker = next(decl for decl in parse(source)['declarations'] if decl['name']['text'] == 'worker')
        using, pattern, consume, returned = worker['body']['statements']
        self.assertEqual([using['kind'], pattern['kind'], consume['kind'], returned['kind']],
                         ['using', 'patternBind', 'bind', 'ret'])
        fallback, = pattern['failure']
        self.assertEqual(fallback['kind'], 'ret')
        argument, = fallback['value']['args']
        self.assertEqual(argument['name'], {'text': 'work_code', 'line': 13, 'column': 45})
        row = next(r for r in ORACLE['positives'] if r['id'] == 'before/worker/2')
        report = self.sites()
        actual, = [s for s in report['statements'] if site_ref(s) == row['expected']['site']]
        self.assertEqual(actual['live'], row['expected']['live'])
        self.assertEqual(actual['trap_duty'], row['expected']['trap_duty'])
        self.assertEqual(actual['visible']['work_code'], row['expected_visible']['work_code'])

    def test_renamed_fallback_expression_is_checked_at_its_own_source_position(self):
        source = self.source().replace('return Err(work_code);', 'return Err(absent);')
        for operation in ('check', 'authoring-sites'):
            with self.subTest(operation=operation):
                with self.assertRaises(Diagnostic) as caught:
                    request(operation, **self.fields(source=source))
                error = caught.exception
                self.assertEqual((error.code, error.token.line, error.token.column), ('S_NAME', 13, 45))
