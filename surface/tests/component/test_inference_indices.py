"""Replay the chain and diamond with shared inputs and inferred results."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import request

HERE = Path(__file__).resolve().parents[1] / 'inference/indices'
VIVE = HERE.parents[3] / 'vive'
GRAPHS = {
    'chain.vive': '''fn first(value) => second(value)?
fn second(value) => third(value)?
fn third(value) => anchor(value)?
pub fn run(n:N):N => first(Result.Ok<Pair,Code>(Pair(n,true)))?
''',
    'diamond.vive': '''fn top(value) => N(left(value)? + right(value)?)
fn left(value) => join(value)?
fn right(value) => join(value)?
fn join(value) => anchor(value)?
pub fn run(n:N):N => top(Result.Ok<Pair,Code>(Pair(n,true)))?
''',
}
TYPES = '''import std.result (Result)
pub domain N = 0..=17
domain Code = 0..=0
record Pair left:N ready:bool derive copy forget
places value:Result<Pair,Code>
'''
ANCHOR = '''fn anchor(value):N
  saved := value
  match saved
    Ok(row) => return if row.ready then row.left else 0
    Err(e) => return N(e)
'''


class InferenceIndices(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.path = Path(scratch.name) / 'late.vive'

    def frames(self, source):
        self.path.write_text(source)
        api = json.loads(subprocess.check_output([VIVE, 'core-api', self.path, '--within']))
        return {p['name']: p['formals'] for p in api['procedures']}

    def test_private_results_reach_the_chain_and_diamond_callers(self):
        for case in json.loads((HERE / 'CASES.json').read_text())['cases']:
            with self.subTest(case=case['id']):
                frames = self.frames(TYPES + GRAPHS[case['source']] + ANCHOR)
                for expected in case['inferred_private_inputs']:
                    arg, result = frames[expected['function']]
                    self.assertEqual(arg['name'], expected['parameter'])
                    ty = arg['ty']
                    args = ','.join(t['name'] for t in ty['arguments'])
                    self.assertEqual(f"{ty['name']}[{args}]", expected['type'])
                    self.assertEqual(result['ty']['name'], 'N')
                run = request('run', path=self.path, entry=case['entry'], inputs=case['semantic_inputs'])
                self.assertEqual(run['observation']['result'], case['semantic_result'])

    def test_repeated_queries_use_the_current_nominal_types(self):
        source = TYPES + GRAPHS['chain.vive'] + ANCHOR
        for name in ('Pair', 'Window', 'Pair'):
            arg, _ = self.frames(source.replace('Pair', name))['first']
            self.assertEqual(arg['ty']['arguments'][0]['name'], name)

    def test_shared_and_explicit_scalar_inputs_need_no_provider(self):
        for declaration in ('fn identity(x:bool) => x', 'places x:bool\nfn identity(x) => x'):
            arg, result = self.frames(declaration + '\npub fn run(y:bool):bool => identity(y)?\n')['identity']
            self.assertEqual((arg['ty']['kind'], result['ty']['kind']), ('bool', 'bool'))
