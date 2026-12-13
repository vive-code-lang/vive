"""Distinguish refusal places from the optional launch bound."""
import unittest

from surface.tools.native_frontend import Diagnostic, request


class SpawnEffectSyntax(unittest.TestCase):
    def test_launch_authority_follows_the_refusal_places(self):
        for bound in ('', '!{}', '!{spawn}'):
            source = f'pub fn run(n:word) -> value:word ! reason:word {bound} => n\n'
            fn, = request('signature', path='', source=source, entry='run')['signatures']
            self.assertEqual(fn['success'], [dict(name='value', type='word')])
            self.assertEqual(fn['failure'], [dict(name='reason', type='word')])
            self.assertEqual(fn.get('effects', []), ['spawn'] if bound == '!{spawn}' else [])

    def test_methods_and_native_bindings_can_declare_a_bound(self):
        source = """pub interface Service
  fn read(n:Self):word !{spawn}
pub extern c fn read(n:word):word !{spawn} = host_read
"""
        for name in ['Service_read', 'read']:
            fn, = request('signature', path='', source=source, entry=name)['signatures']
            self.assertEqual(fn['effects'], ['spawn'])

    def test_invalid_bounds_locate_the_offending_token(self):
        for before, rest, code in [
            ('!{', 'io}', 'S_EFFECT'),
            ('!{spawn,', 'io}', 'S_EFFECT'),
            ('!{spawn,', 'spawn}', 'S_EFFECT'),
            ('!{} ', '!{spawn}', 'S_EFFECT'),
            ('!{spawn ', 'spawn}', 'S_SYNTAX'),
            ('!{', ',spawn}', 'S_SYNTAX'),
            ('!{spawn,', '}', 'S_SYNTAX'),
        ]:
            header = 'pub fn run(n:word):word ' + before
            source = 'module effects\n' + header + rest + ' => n\n'
            with self.subTest(bound=before + rest):
                with self.assertRaises(Diagnostic) as caught:
                    request('parse', path='', source=source)
                error = caught.exception
                self.assertEqual((error.code, error.token.line, error.token.column),
                                 (code, 2, len(header) + 1))
                if before == '!{spawn,' and rest == 'spawn}':
                    self.assertIn('duplicate effect', error.message)
