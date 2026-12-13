"""A forwarded Result must keep the declared payload types on both arms."""
import unittest

from surface.tests.native import Diagnostic, request

TYPES = '''import std.result (Result)
pub domain N = 0..=10
pub domain E = 20..=21
'''
HELPER = 'fn g(n:N) => Result.Ok<N,E>(n)\n'
ENTRY = 'pub fn f(n:N):Result<N,E>'


def observe(operation, source, **fields):
    return request(operation, path='forward.vive', source=TYPES + source, entry='f', **fields)


class ForwardingContracts(unittest.TestCase):
    def test_exact_nominal_payload_contracts_and_mismatch_location(self):
        for ty in ('Result<E,N>', 'Result<bool,E>', 'Result<N,bool>', 'Result<Other,E>'):
            source = 'pub domain Other = 0..=10\n' + HELPER + f'pub fn f(n:N):{ty}\n  return g(n)?\n'
            with self.subTest(result=ty), self.assertRaises(Diagnostic) as caught:
                observe('check', source)
            self.assertEqual(caught.exception.token.line, 7)
            self.assertIn('Result<N,E>', caught.exception.message)
            self.assertIn(ty, caught.exception.message)

    def test_arity_names_and_scalar_uses(self):
        for expr, reason in [
                ('g()?', 'expects 1'), ('g(0,1)?', 'expects 1'),
                ('missing()?', 'missing'), ('g(true)?', 'bool'), ('g(11)?', 'outside'),
                ('Result.Ok<N,E>(g(0)?)', 'Result<N,E>'), ('scalar()?', 'Result<N,E>')]:
            with self.subTest(expr=expr), self.assertRaises(Diagnostic) as caught:
                observe('check', HELPER + 'fn scalar():N => 0\n' + ENTRY + ' => ' + expr + '\n')
            self.assertIn(reason, caught.exception.message)

    def test_api_and_private_result_inference_ignore_helper_order(self):
        entry = ENTRY + ' => g(n)?\n'
        direct = ENTRY + ' => Result.Ok<N,E>(n)\n'
        for source in (HELPER + entry, entry + HELPER):
            self.assertEqual(observe('api', source), observe('api', direct))

    def test_forwarding_is_terminal_and_must_cover_all_paths(self):
        source = HELPER + ENTRY + '\n  if n == 0 then return g(n)?\n'
        with self.assertRaises(Diagnostic):
            observe('check', source)
        source += '  return Result.Err<N,E>(20)\n'
        for n, tag, value in ((0, 'Ok', 0), (1, 'Err', 20)):
            actual = observe('run', source, inputs=[n])['observation']['result']
            self.assertEqual(actual, {'tag': tag, 'payload': [value]})
