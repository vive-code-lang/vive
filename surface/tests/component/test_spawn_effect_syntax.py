"""Located function effects, independent of type checking and worker admission."""
import unittest

from surface.tests.native import Diagnostic, parse


PREFIX = 'module effects; domain N=0..9; '


class SpawnEffectSyntax(unittest.TestCase):
    def function(self, signature, body='{ return n; }'):
        return parse(PREFIX + signature + body)['declarations'][1]

    def refused(self, signature, code, spelling):
        source = PREFIX + signature + '{ return n; }'
        with self.assertRaises(Diagnostic) as caught:
            parse(source)
        error = caught.exception
        self.assertEqual(error.code, code)
        line = source.splitlines()[error.token.line - 1]
        self.assertTrue(line[error.token.column - 1:].startswith(spelling), error.record())
        return error

    def test_absent_empty_and_spawn_annotations_keep_distinct_signature_values(self):
        plain = self.function('pub run(n:N)->N ')
        empty = self.function('pub run(n:N)->N !{} ')
        spawn = self.function('pub run(n:N)->N !{spawn} ')
        self.assertIsNone(plain['effects'])
        self.assertEqual(empty['effects'], [])
        self.assertEqual([t['text'] for t in spawn['effects']], ['spawn'])
        for fn in (plain, empty, spawn):
            self.assertTrue(fn['public'])
            self.assertEqual(fn['result']['name']['text'], 'N')
            self.assertEqual([(p['name']['text'], p['type']['name']['text']) for p in fn['params']], [('n', 'N')])
            self.assertEqual(fn['body']['statements'][0]['kind'], 'ret')
            self.assertEqual([t['text'] for t in fn['bodySpan']], ['{', '}'])

    def test_located_body_span_still_starts_at_body_after_annotation(self):
        source = '''module effects;
domain N=0..9;
run(n:N)->Result[N,N] ! /* annotation trivia */ { spawn }
{
    if true { return Ok(n); } else { return Err(n); }
}
'''
        fn = parse(source, path='effect.vive')['declarations'][1]
        self.assertEqual([t['text'] for t in fn['effects']], ['spawn'])
        result = fn['result']
        self.assertEqual((result['kind'], result['ok']['text'], result['err']['text']), ('result', 'N', 'N'))
        self.assertEqual([(t['text'], t['line'], t['column']) for t in fn['bodySpan']], [('{', 4, 1), ('}', 6, 1)])

    def test_unknown_duplicate_and_repeated_annotations_are_effect_diagnostics(self):
        for signature, token in [
            ('run(n:N)->N !{io} ', 'io'),
            ('run(n:N)->N !{spawn,io} ', 'io'),
            ('run(n:N)->N !{spawn,spawn} ', 'spawn'),
            ('run(n:N)->N !{} !{spawn} ', '!'),
        ]:
            with self.subTest(signature=signature):
                self.refused(signature, 'S_EFFECT', token)
        error = self.refused('run(n:N)->N !{spawn,spawn} ', 'S_EFFECT', 'spawn')
        self.assertIn('duplicate effect', error.message)
        self.assertEqual((error.token.line, error.token.column), (1, len(PREFIX + 'run(n:N)->N !{spawn,') + 1))

    def test_binding_and_bodyless_annotations_refuse_without_changing_plain_forms(self):
        for suffix in ('= worker;', ';'):
            for annotation in ('!{}', '!{spawn}'):
                with self.subTest(suffix=suffix, annotation=annotation):
                    error = self.refused('run(n:N)->N ' + annotation + suffix, 'S_EFFECT', '!')
                    self.assertIn('ordinary function body', error.message)
        bound = self.function('run(n:N)->N = worker;', '')
        prototype = self.function('run(n:N)->N;', '')
        for fn in (bound, prototype):
            self.assertIsNone(fn['effects'])
            self.assertIsNone(fn['bodySpan'])
        self.assertEqual(bound['body']['target']['text'], 'worker')
        self.assertEqual(prototype['body']['kind'], 'signature')

    def test_malformed_annotation_delimiters_keep_syntax_diagnostics(self):
        self.refused('run(n:N)->N !spawn ', 'S_SYNTAX', 'spawn')
        self.refused('run(n:N)->N !{spawn spawn} ', 'S_SYNTAX', 'spawn')
        self.refused('run(n:N)->N !{,spawn} ', 'S_SYNTAX', ',')
        self.refused('run(n:N)->N !{spawn,} ', 'S_SYNTAX', '}')


if __name__ == '__main__':
    unittest.main()
