"""Private results depend on the defining expression, even across forward calls."""
from ctypes import c_uint64 as Word
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from core.tests.integration.scalar_cases import CORE, Probe, check_probes

PACKET = Path(__file__).resolve().parents[1] / 'inference/private-scalar-returns'
EXAMPLE = CORE.parent / 'surface/spec/examples/private-scalar-return.vive'
BIN = CORE / '.lake/build/bin'
DOMAINS = 'domain N = 2..=9\ndomain Other = 2..=9\n'


class PrivateScalarReturns(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name) / 'private.vive'

    def refuses(self, source, reason):
        self.path.write_text(source)
        proc = subprocess.run([BIN / 'vive', 'check', self.path], capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(reason, proc.stderr)

    def test_forward_calls_keep_their_width_and_refusal(self):
        rows = json.loads((PACKET / 'CASES.json').read_text())['rows']
        probes = [
            Probe(name, [Word, Word], Word,
                  [(*r['inputs'], r['expected']['words'][0] if r['expected']['ok'] else None)
                   for r in rows if r['entry'] == name])
            for name in dict.fromkeys(r['entry'] for r in rows)
        ]
        original = EXAMPLE.read_text()
        explicit = original.replace('leaf(value:N) =>', 'leaf(value:N):N =>').replace(
            'relay(value:N, gate:Gate) =>', 'relay(value:N, gate:Gate):N =>').replace(
            'invert(value:bool) =>', 'invert(value:bool):bool =>')
        for text in (original, explicit):
            header, *functions = re.split(r'(?m)^(?=(?:pub )?fn )', text)
            for order in (functions, functions[::-1]):
                self.path.write_text(header + '\n'.join(order))
                check_probes(self.path, probes)

    def test_body_edit_changes_result_without_changing_the_public_interface(self):
        states = json.loads((PACKET / 'CACHE.json').read_text())['same_cache_steps']
        declarations = []
        for state in states:
            leaf = 'Other(7)' if state['body'] == 'changed' else 'N(3)'
            self.path.write_text(DOMAINS + f"""pub domain Gate = 0..=1
pub domain Out = 0..=99
fn cache_leaf() => {leaf}
pub fn run(gate spare:Gate):Out => Out(cache_leaf()?)
""")
            declarations.append(json.loads(subprocess.check_output([BIN / 'declarations', self.path])))
            check_probes(self.path, [Probe('run', [Word, Word], Word, [
                (*state['inputs'], state['expected']['words'][0])])])
        self.assertEqual(declarations, [declarations[0]] * len(states))

    def test_match_infers_a_domain_from_a_generic_helper(self):
        self.path.write_text("""import std.result (Result)
pub domain N = 0..=9
fn identity<T>(x:T) => x
fn leaf() => identity(N(3))?
fn probe(n:N):Result<N,N> => if n == 0 then Err(n) else Ok(n)
pub fn run(n:N):N
  picked := match probe(n)?
    Ok(_) => leaf()?
    Err(_) => 4
  return picked
""")
        check_probes(self.path, [Probe('run', [Word], Word, [(0, 4), (9, 3)])])

    def test_caller_cannot_select_a_private_result_domain(self):
        a, b = '  left:N := echo(3)?\n', '  right:Other := echo(4)?\n'
        for assignments in (a + b, b + a):
            self.refuses(DOMAINS + 'fn echo(x:N) => x\npub fn run():word\n' +
                         assignments + '  return word(left) + word(right)\n', "'echo' returns N")
        self.refuses(DOMAINS + 'fn literal() => 3\npub fn run()\n  n:N := literal()?\n',
                     "'literal' returns word")

    def test_a_recursive_result_needs_a_declared_anchor(self):
        source = """fn first(n:word) => if n == 0 then 7 else second(n-1)?
fn second(n:word) => first(n)?
pub fn run():word => first(4)?
"""
        self.refuses(source, 'declare the result type')
        self.path.write_text(source.replace('second(n:word) =>', 'second(n:word):word =>'))
        check_probes(self.path, [Probe('run', [], Word, [(7,)])])

    def test_an_omission_cannot_change_a_public_or_statement_exit(self):
        self.refuses('pub fn run(n:word) => n\n', 'declare the result type')
        self.refuses('fn unused()\n  return 3\npub fn run():word => 1\n', 'expected 0 return values')
        for mode in ('edit', 'take'):
            self.refuses(f'fn caller({mode} x) => true\n', "missing type for 'x'")


if __name__ == '__main__':
    unittest.main()
