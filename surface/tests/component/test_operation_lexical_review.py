"""Adversarial review controls use authored source and independent boundaries."""
from copy import deepcopy
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic, Parser, Token
from surface.compiler.modules import Graph, load
from surface.compiler.operation_lexical_source import elaborate, parse, probe
from surface.compiler.operation_units import emit_unit
from surface.tools.context import describe, inspect

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/operations/whole_read/lexical'


class LexicalReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (HERE / 'source/selector.vive').read_text()
        record = json.loads((ROOT / 'docs/research/results/operation-lexical-source-selector.json').read_text())
        cls.interface = json.loads(next(c['stdout'] for c in record['commands'] if c['label'] == 'baseline-query'))

    def prepare(self, directory, source=None):
        path = Path(directory) / 'candidate.vive'; path.write_text(self.source if source is None else source)
        provider = Path(directory) / 'provider.vive'; provider.write_text('// queried fixture source is not executed here\n')
        return path, CoreLibrary(provider, deepcopy(self.interface), output_directory=directory)

    def test_gate_requires_module_parser_and_preserves_unbalanced_header_errors(self):
        for text in (self.source, 'module m; finish(ack:late_ack.notice(slot)'):
            errors = []
            for gate in (False, True):
                with self.assertRaises(Diagnostic) as caught:
                    Parser(text, experimental_lexical=gate).parse()
                errors.append(caught.exception.record())
            self.assertEqual(errors[0], errors[1])
        scalar = 'module m; f(x:Bool)->Bool { return x; }'
        for gate in (False, True):
            fn = Parser(scalar, allow_imports=True, experimental_lexical=gate).parse()[2]['f']
            self.assertIsNone(fn.lexical); self.assertIsNotNone(fn.body)
        malformed = 'module m; f(x:Bool)=core.target_first(value:0) {} else {}'
        for gate, code in ((False, 'S_LEX_INPUT'), (True, 'S_LEX_INPUT')):
            with self.assertRaises(Diagnostic) as caught:
                Parser(malformed, allow_imports=True, experimental_lexical=gate).parse()
            self.assertEqual(caught.exception.code, code)

    def test_empty_header_cannot_reinterpret_the_old_nested_return_corpus(self):
        directory = ROOT / 'surface/tests/operations/settlement/nested/source/scoped'
        for name in ('inferred', 'explicit', 'ambient', 'generation'):
            text = (directory / (name + '.vive')).read_text()
            old = Parser(text, allow_imports=True).parse()[2]['finish']
            self.assertIsNotNone(old.forwarding.branches)
            changed, count = re.subn(r'\bfinish\s*=', 'finish()=', text)
            self.assertEqual(count, 1)
            with self.subTest(name=name), self.assertRaises(Diagnostic) as caught:
                Parser(changed, allow_imports=True, experimental_lexical=True).parse()
            self.assertEqual(caught.exception.code, 'S_SYNTAX')

    def test_scope_refusals_do_not_consult_missing_or_present_provider(self):
        corpus = json.loads((HERE / 'modules/cases.json').read_text())
        head, body = self.source.split(';', 1)
        with tempfile.TemporaryDirectory() as directory:
            for case in corpus['scope_refusals']:
                text = head + ';\n' + case.get('prefix', '') + body.lstrip() + case.get('suffix', '')
                if 'extra_lexical' in case: text += body.replace('finish(', case['extra_lexical'] + '(', 1)
                path, library = self.prepare(directory, text)
                for name, value in case.get('files', {}).items(): (Path(directory) / name).write_text(value)
                for provider in (None, library):
                    with patch('surface.compiler.operation_lexical_source.elaborate', side_effect=AssertionError('lookup')):
                        with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                            load(path, provider, experimental_lexical=True)
                    self.assertEqual(caught.exception.code, case['code'])

    def test_checked_override_is_bounded_captured_and_stale_on_disk_edit(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory, 'module old;')
            override = '// checked override\n' + self.source
            graph = Graph(path, override, experimental_lexical=True)
            root = graph.read(graph.entry, Token('', 1, 1)); graph.check(root, library)
            self.assertEqual(graph.source_files(), {'candidate.vive': override})
            with self.assertRaises(Diagnostic) as caught:
                load(path, library, source=override + '\n//' + 'x' * 65536, experimental_lexical=True)
            self.assertEqual(caught.exception.code, 'S_LIMIT')
            def changed(*args):
                result = elaborate(*args); path.write_text('module changed;'); return result
            with patch('surface.compiler.operation_lexical_source.elaborate', side_effect=changed):
                with self.assertRaises(Diagnostic) as caught:
                    load(path, library, source=override, experimental_lexical=True)
            self.assertEqual(caught.exception.code, 'S_STALE')

    def test_logical_symlink_read_detects_retargeting(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            other = Path(directory) / 'other.vive'; other.write_text(self.source)
            link = Path(directory) / 'alias.vive'; link.symlink_to(path.name)
            graph = Graph(path, experimental_lexical=True)
            root = graph.read(graph.root / link.name, Token('', 1, 1))
            def changed(*args):
                result = elaborate(*args); link.unlink(); link.symlink_to(other.name); return result
            with patch('surface.compiler.operation_lexical_source.elaborate', side_effect=changed):
                with self.assertRaises(Diagnostic) as caught: graph.check(root, library)
            self.assertEqual(caught.exception.code, 'S_STALE')

    def test_maps_and_context_keep_exact_crlf_unicode_and_tab_positions(self):
        text = self.source.replace('finish(', '/* ゆず */\tfinish(', 1).replace('\n', '\r\n')
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory, text)
            checked = load(path, library, source=text, experimental_lexical=True)
            context = describe(checked, 'finish')['functions']['finish']
            self.assertEqual(context['declaration'], text[text.index('finish('):text.rindex('}') + 1])
            body = checked.operation_body_units['finish']; code, maps = emit_unit(checked, 'finish')
            control = probe(self.source, library, source_name='candidate.vive')
            self.assertEqual(code, control.emit()[0])
            self.assertEqual(body.contract(), control.contract())
            locations = context['locations']
            self.assertEqual([r['operation'] for r in locations['calls']],
                             ['target_first', 'late_ack', 'recycle', 'on_ready', 'on_retired', 'on_late', 'on_pending'])
            for row in [*locations['inputs'], *locations['calls']]:
                line = text.splitlines()[row['line'] - 1][row['column'] - 1:]
                self.assertTrue(line.startswith(row.get('name', row.get('operation'))) or
                                line.startswith('core.' + row.get('operation', '')))
                self.assertEqual(row['source'], 'candidate.vive')
            self.assertEqual([r['core_line'] for r in maps], [i for i, line in enumerate(code.splitlines(), 1)
                              if line.strip() and not line.startswith('import ')])
            for row in maps:
                self.assertTrue(code.splitlines()[row['core_line'] - 1].strip())
                self.assertEqual(row['source'], 'candidate.vive')
            # Synthetic first-edge cleanup has an explicit origin, never a fallback.
            self.assertIs(body.positions[('ok',)], body.source.target)
            del body.positions[('ok',)]
            with self.assertRaises(KeyError): body.emit()

    def test_private_issuers_and_literal_boundaries_remain_explicit(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            for old, new, code in [('late_ack.notice(slot)', 'decode_ack.notice(slot)', 'S_LEX_INPUT'),
                                  ('return on_ready();', 'return decode_ack();', 'S_LEX_BIND')]:
                path.write_text(self.source.replace(old, new))
                with self.assertRaises(Diagnostic) as caught: load(path, library, experimental_lexical=True)
                self.assertEqual(caught.exception.code, code)
            for literal, value in [('0', 0), ('00', 0), ('4294967295', 4294967295)]:
                node = parse(self.source.replace('value:0', 'value:' + literal))
                self.assertEqual(node.literals, {'value': value})
                old = Parser('module m; finish=core.target_first(value:' + literal +
                    ') { return(data,late); } else { return(both); }', allow_imports=True).parse()[2]['finish']
                self.assertEqual(old.forwarding.bindings[0][1].value, value)
            with self.assertRaises(Diagnostic) as caught: parse(self.source.replace('value:0', 'value:4294967296'))
            self.assertEqual(caught.exception.code, 'S_LEX_WORD')


if __name__ == '__main__':
    unittest.main()
