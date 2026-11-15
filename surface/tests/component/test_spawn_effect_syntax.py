"""Signature-only effect syntax; no checker, spawn body or runtime grant."""
import unittest

from surface.compiler.model import Diagnostic, Function, ResultType, Token
from surface.compiler.parser import Parser


class SpawnEffectSyntax(unittest.TestCase):
    def parse(self, signature, body='{ return n; }'):
        return Parser('module effects; domain N=0..9; ' + signature + body).parse()[2]['run']

    def refused(self, signature, code, text):
        with self.assertRaises(Diagnostic) as caught:
            self.parse(signature)
        self.assertEqual(caught.exception.code, code)
        self.assertEqual(caught.exception.token.text, text)
        return caught.exception

    def test_absent_empty_and_spawn_annotations_keep_distinct_signature_values(self):
        plain = self.parse('pub run(n:N)->N ')
        empty = self.parse('pub run(n:N)->N !{} ')
        spawn = self.parse('pub run(n:N)->N !{spawn} ')
        self.assertIsNone(plain.declared_effects)
        self.assertEqual(empty.declared_effects, ())
        self.assertEqual(spawn.declared_effects, ('spawn',))
        for fn in (plain, empty, spawn):
            self.assertEqual((fn.public, fn.result, fn.annotations), (True, 'N', {'n': 'N'}))
            self.assertEqual(fn.body[0].kind, plain.body[0].kind)
            self.assertEqual(tuple(t.text for t in fn.body_span), ('{', '}'))
        self.assertIsNone(Function('old', Token('old', 1, 1), False, [], 'N', []).declared_effects)

    def test_located_body_span_still_starts_at_body_after_annotation(self):
        source = '''module effects;
domain N=0..9;
run(n:N)->Result[N,N] ! /* annotation trivia */ { spawn }
{
    if true { return Ok(n); } else { return Err(n); }
}
'''
        fn = Parser(source, source_name='effect.vive').parse()[2]['run']
        self.assertEqual(fn.declared_effects, ('spawn',))
        self.assertEqual(fn.result, ResultType('N', 'N'))
        self.assertEqual([(t.text, t.line, t.column, t.source) for t in fn.body_span],
                         [('{', 4, 1, 'effect.vive'), ('}', 6, 1, 'effect.vive')])

    def test_unknown_duplicate_and_repeated_annotations_are_effect_diagnostics(self):
        for signature, token in [
            ('run(n:N)->N !{io} ', 'io'),
            ('run(n:N)->N !{spawn,io} ', 'io'),
            ('run(n:N)->N !{spawn,spawn} ', 'spawn'),
            ('run(n:N)->N !{} !{spawn} ', '!')]:
            with self.subTest(signature=signature): self.refused(signature, 'S_EFFECT', token)
        error = self.refused('run(n:N)->N !{spawn,spawn} ', 'S_EFFECT', 'spawn')
        self.assertIn('duplicate effect', error.message)
        self.assertEqual((error.token.line, error.token.column),
                         (1, len('module effects; domain N=0..9; run(n:N)->N !{spawn,') + 1))

    def test_binding_and_bodyless_annotations_refuse_without_changing_plain_forms(self):
        for suffix in ('= worker;', ';'):
            for annotation in ('!{}', '!{spawn}'):
                with self.subTest(suffix=suffix, annotation=annotation):
                    error = self.refused('run(n:N)->N ' + annotation + suffix, 'S_EFFECT', '!')
                    self.assertIn('ordinary function body', error.message)
        bound = self.parse('run(n:N)->N = worker;', '')
        prototype = self.parse('run(n:N)->N;', '')
        self.assertIsNone(bound.declared_effects)
        self.assertIsNone(prototype.declared_effects)
        self.assertEqual(bound.core_target.token.text, 'worker')
        self.assertIsNone(bound.body_span)
        self.assertIsNone(prototype.body_span)

    def test_malformed_annotation_delimiters_keep_syntax_diagnostics(self):
        self.refused('run(n:N)->N !spawn ', 'S_SYNTAX', 'spawn')
        self.refused('run(n:N)->N !{spawn spawn} ', 'S_SYNTAX', 'spawn')


if __name__ == '__main__': unittest.main()
