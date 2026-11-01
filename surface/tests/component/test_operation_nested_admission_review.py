"""Independent counterexamples from the pre-admission review, not native claims."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Parser
from surface.compiler.modules import load
from surface.compiler.operation_bodies import parse_branches
from surface.tests.component import test_operation_nested_compatibility as compatibility


class OperationNestedAdmissionReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        compatibility.OperationNestedCompatibility.setUpClass()
        cls.control = compatibility.OperationNestedCompatibility()

    def checked(self, source, enabled=True):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'client.vive'
            path.write_text(source)
            return load(path, self.control.library(), experimental_nested=enabled)

    def diagnostic(self, source, enabled):
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source, enabled)
        error = caught.exception
        return error.code, error.message, error.token.line, error.token.column

    def test_all_frozen_source_refusals_keep_complete_diagnostics(self):
        base = (compatibility.COMPOSITION / self.control.legacy['base']).read_text()
        for case in self.control.legacy['negative']:
            source = base.replace(case['old'], case['new'])
            with self.subTest(case=case['id']):
                self.assertEqual(self.diagnostic(source, False), self.diagnostic(source, True))

    def test_flat_action_overflow_keeps_its_existing_diagnostic(self):
        source = ('module completion; finish = core.target_first(value:0) { w := 0; '
                  + 'exchange(data,0,w) else {} ' * 254 + 'drop(data); return(w,late); }')
        self.assertEqual(self.diagnostic(source, False), self.diagnostic(source, True))
        self.assertEqual(self.diagnostic(source, True)[0], 'S_BODY_PLAN')

    def test_eighteen_frozen_module_refusals_keep_complete_diagnostics(self):
        corpus = json.loads((compatibility.COMPOSITION / 'public-source.json').read_text())
        base = (compatibility.COMPOSITION / corpus['base']).read_text()
        self.assertEqual(len(corpus['negative']), 18)
        for case in corpus['negative']:
            source = case.get('source', base)
            if 'old' in case:
                source = source.replace(case['old'], case['new'])
            if 'insert_after_module' in case:
                source = source.replace('module completion;\n', 'module completion;\n' + case['insert_after_module'])
            source += case.get('append', '')
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'client.vive'
                path.write_text(source)
                for name, content in case.get('files', {}).items():
                    (path.parent / name).write_text(content)
                errors = []
                for enabled in (False, True):
                    library = self.control.library() if case.get('core_library', True) else None
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library, experimental_nested=enabled)
                    error = caught.exception
                    errors.append((error.code, error.message, error.token.line, error.token.column))
                self.assertEqual(errors[0], errors[1])
                self.assertEqual(errors[0][0], case['diagnostic'])

    def test_nested_terminal_errors_precede_any_provider_elaboration(self):
        cases = (
            ('finish { inspect() both {} }', '}', 'needs a terminal'),
            ('finish { inspect() both { x := 0; } }', '}', 'needs a terminal'),
            ('finish { inspect() both { return (); } drop(x); }', 'drop', 'terminate'),
            ('finish { inspect() both { return (); drop(x); } }', 'drop', 'terminate'),
            ('finish { return (answer:1); drop(x); }', 'drop', 'terminate'),
        )
        for source, spelling, message in cases:
            with self.subTest(source=source):
                parser = Parser(source)
                name = parser.name()
                with self.assertRaises(Diagnostic) as caught:
                    parse_branches(parser, name, allow_nested=True)
                self.assertEqual(caught.exception.code, 'S_BODY_SCOPE')
                self.assertEqual(caught.exception.token.text, spelling)
                self.assertIn(message, caught.exception.message)

    def test_generated_identity_return_counts_at_the_expanded_boundary(self):
        pairs = ' '.join(f'n{i} := 0; drop(n{i});' for i in range(62))
        prefix = 'module completion; finish = core.target_first(value:0) { '
        # One call + two 127-action children + one generated identity return = 256.
        allowed = prefix + 'fixture_choice() both { ' + pairs + 'w := 0; drop(data); return(w,late); } }'
        self.assertEqual(self.checked(allowed).operation_contract('finish')['identity_forwarded_exits'], ['err'])
        # One prefix action + one call + two 127-action children + identity = 257.
        refused = prefix + 'w := 0; fixture_choice() both { ' + pairs + 'drop(w); drop(data); return(late); } }'
        self.assertEqual(self.diagnostic(refused, True)[0], 'S_LIMIT')

    def test_depth_is_not_a_total_call_limit(self):
        def branch(depth):
            if not depth:
                return 'return ();'
            child = branch(depth - 1)
            return 'fixture_choice() { ' + child + ' } else { ' + child + ' }'
        # 63 calls, depth six, 128 total actions including the omitted outer err.
        source = 'module completion; finish = core.fixture_choice() { ' + branch(6) + ' }'
        self.assertEqual(self.checked(source).operation_contract('finish')['ordinary_exits'],
                         {'ok': ['slot'], 'err': ['slot']})
        body = 'return ();'
        for _ in range(32):
            body = 'fixture_choice() { ' + body + ' } else { return (); }'
        prefix = 'module completion; finish = core.fixture_choice() { '
        self.checked(prefix + body + ' }')
        self.assertEqual(self.diagnostic(prefix + 'fixture_choice() { ' + body +
                                        ' } else { return (); } }', True)[0], 'S_LIMIT')


if __name__ == '__main__':
    unittest.main()
