"""Independent counterexamples from the pre-admission review, not native claims."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic
from surface.tests.native import load
from surface.tests.fixtures.operations import operation_contract
from surface.tests.fixtures.operations import NestedOperations, COMPOSITION


class OperationNestedAdmissionReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.control = NestedOperations()

    def checked(self, source, enabled=True):
        return load('client.vive', self.control.library(), source=source, experimental_nested=enabled)

    def diagnostic(self, source, enabled):
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source, enabled)
        error = caught.exception
        return error.code, error.message, error.token.line, error.token.column

    def test_all_frozen_source_refusals_keep_complete_diagnostics(self):
        base = (COMPOSITION / self.control.legacy['base']).read_text()
        for case in self.control.legacy['negative']:
            source = base.replace(case['old'], case['new'])
            with self.subTest(case=case['id']):
                self.assertEqual(self.diagnostic(source, False), self.diagnostic(source, True))

    def test_eighteen_frozen_module_refusals_keep_complete_diagnostics(self):
        corpus = json.loads((COMPOSITION / 'public-source.json').read_text())
        base = (COMPOSITION / corpus['base']).read_text()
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
                text = source.replace("finish", "module m; finish=core.missing()", 1)
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(text)
                self.assertEqual(caught.exception.code, 'S_BODY_SCOPE')
                site = caught.exception.token
                self.assertTrue(text.splitlines()[site.line-1][site.column-1:].startswith(spelling))
                self.assertIn(message, caught.exception.message)

if __name__ == '__main__':
    unittest.main()
