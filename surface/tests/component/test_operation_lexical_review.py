"""Adversarial review controls use authored source and independent boundaries."""
from copy import deepcopy
import json
from pathlib import Path
import re
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, load, parse
from surface.tools.authored_source import Graph
from surface.tests.fixtures.operations import emit_unit, operation_contract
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
        return path, Provider(provider, deepcopy(self.interface), output_directory=directory)

    def test_module_parser_preserves_unbalanced_headers_and_scalar_bodies(self):
        self.assertEqual(parse(self.source)['declarations'][0]['body']['kind'], 'operation')
        with self.assertRaises(Diagnostic): parse('module m; finish(ack:late_ack.notice(slot)')
        scalar = 'module m; f(x:Bool)->Bool { return x; }'
        self.assertEqual(parse(scalar)['declarations'][0]['body']['kind'], 'statements')
        malformed = 'module m; f(x:Bool)=core.target_first(value:0) {} else {}'
        with tempfile.TemporaryDirectory() as directory:
            path, provider = self.prepare(directory, malformed)
            for gate in (False, True):
                with self.assertRaises(Diagnostic) as caught: load(path, provider, experimental_lexical=gate)
                self.assertEqual(caught.exception.code, 'S_LEX_INPUT')

    def test_empty_header_cannot_reinterpret_the_old_nested_return_corpus(self):
        directory = ROOT / 'surface/tests/operations/settlement/nested/source/scoped'
        for name in ('inferred', 'explicit', 'ambient', 'generation'):
            text = (directory / (name + '.vive')).read_text()
            old = parse(text)['declarations'][0]
            self.assertEqual(old['body']['kind'], 'operation')
            changed, count = re.subn(r'\bfinish\s*=', 'finish()=', text)
            self.assertEqual(count, 1)
            with self.subTest(name=name), self.assertRaises(Diagnostic) as caught:
                load(directory/(name+'.vive'), Provider(ROOT/'core/bench/resource/owned-read/protocol.vive',self.interface), source=changed)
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
                    with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                        load(path, provider, experimental_lexical=True)
                    self.assertEqual(caught.exception.code, case['code'])

    def test_checked_override_is_bounded_captured_and_stale_on_disk_edit(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory, 'module old;')
            override = '// checked override\n' + self.source
            graph = Graph(path, path.read_bytes(), source=override, experimental_lexical=True)
            graph.selection('finish', library)
            self.assertEqual(graph.source_files(), {'candidate.vive': override})
            with self.assertRaises(Diagnostic) as caught:
                load(path, library, source=override + '\n//' + 'x' * 65536)
            self.assertEqual(caught.exception.code, 'S_LIMIT')
            path.write_text('module changed;')
            self.assertFalse(graph.unchanged())

    def test_logical_symlink_read_detects_retargeting(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            other = Path(directory)/'other.vive'; other.write_text(self.source)
            link = Path(directory)/'alias.vive'; link.symlink_to(path.name)
            graph = Graph(link, link.read_bytes())
            graph.selection('finish', library)
            self.assertTrue(graph.unchanged())
            link.unlink(); link.symlink_to(other.name)
            self.assertFalse(graph.unchanged())

    def test_maps_and_context_keep_exact_crlf_unicode_and_tab_positions(self):
        text = self.source.replace('finish(', '/* ゆず */\tfinish(', 1).replace('\n', '\r\n')
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory, text)
            checked = load(path, library, source=text, experimental_lexical=True)
            context = describe(checked, 'finish')['functions']['finish']
            self.assertEqual(context['declaration'], text[text.index('finish('):text.rindex('}') + 1])
            code, maps = emit_unit(checked, 'finish')
            control = load(path, library, source=self.source)
            self.assertEqual(code, emit_unit(control, 'finish')[0])
            self.assertEqual(context['roles'], operation_contract(control, 'finish')['roles'])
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
            drops = [r for r in maps if code.splitlines()[r['core_line']-1].strip().startswith('drop ')]
            self.assertTrue(drops)
            for r in drops:
                self.assertTrue(text.splitlines()[r['line']-1][r['column']-1:].startswith('core.target_first'))

    def test_private_issuers_and_literal_boundaries_remain_explicit(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            for old, new, code in [('late_ack.notice(slot)', 'decode_ack.notice(slot)', 'S_LEX_INPUT'),
                                  ('return on_ready();', 'return decode_ack();', 'S_LEX_BIND')]:
                path.write_text(self.source.replace(old, new))
                with self.assertRaises(Diagnostic) as caught: load(path, library, experimental_lexical=True)
                self.assertEqual(caught.exception.code, code)
            for literal, value in [('0', 0), ('00', 0), ('4294967295', 4294967295)]:
                for source in (self.source.replace('value:0', 'value:' + literal),
                               'module m; finish=core.target_first(value:'+literal+
                               ') { return(data,late); } else { return(both); }'):
                    checked=load(path,library,source=source)
                    self.assertEqual(operation_contract(checked,'finish')['bound_literals'],{'value':value})
            with self.assertRaises(Diagnostic) as caught: load(path,library,source=self.source.replace('value:0','value:4294967296'))
            self.assertEqual(caught.exception.code, 'S_LEX_WORD')


if __name__ == '__main__':
    unittest.main()
