"""Name forwarding and positional wrappers share the frozen call histories."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, request
from surface.tools import context, edit

HERE = Path(__file__).resolve().parents[1] / 'modules/forwarders'
BINDINGS = HERE / 'bindings.vive'
BAD = 'pub fn wrong(n:c.Value):c.Value => c.add(n, unknown:1)\n'


def contracts(path, module, alias='c'):
    def ty(item):
        return item['type'].replace(alias + '.', module + '.')

    public = {}
    for fn in request('signature', path=path)['signatures']:
        if fn['scope'] != 'local' or not fn['public']:
            continue
        result, = fn['success']
        result = ty(result)
        if result.startswith('Result<'):
            result = {'Result': result[7:-1].split(',')}
        public[fn['name']] = dict(parameters=[[p['name'], ty(p)] for p in fn['parameters']], result=result)
    return public


class Forwarders(unittest.TestCase):
    def copy(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        for path in HERE.glob('*.vive'):
            shutil.copy(path, scratch.name)
        return Path(scratch.name) / 'bindings.vive'

    def test_named_and_positional_calls_match_independent_contracts_and_results(self):
        for packet, module in (('cases', 'contracts'), ('asymmetric', 'asymmetric_contracts')):
            corpus = json.loads((HERE / (packet + '.json')).read_text())
            named, positional = HERE / corpus['source'], HERE / corpus['explicit_control']
            self.assertEqual(contracts(named, module), corpus['api_contracts'])
            self.assertEqual(request('api', path=named), request('api', path=positional))
            for case in corpus['cases']:
                for path in (named, positional):
                    with self.subTest(case=case['id'], path=path.name):
                        fields = dict(path=path, entry=case['entry'], inputs=case['inputs'])
                        expected = case['expected']
                        if any(n > 7 for n in case['inputs']):
                            self.assertEqual(expected['status'], 'trap')
                            with self.assertRaises(Diagnostic) as caught:
                                request('run', **fields)
                            self.assertEqual(caught.exception.code, 'S_INPUT')
                            continue
                        run = request('run', **fields)['observation']
                        if expected['status'] == 'trap':
                            self.assertEqual(run, {'status': 'err', 'result': None})
                            continue
                        result = run['result']
                        if isinstance(result, dict):
                            tag = {'Ok': 0, 'Err': 1, 'Good': 0, 'Bad': 1}[result['tag']]
                            words = [tag, *result['payload']]
                        else:
                            words = [result]
                        self.assertEqual(words, expected['words'])

    def test_one_operand_cannot_supply_a_call_list(self):
        source = """fn sum(left:word,right:word=7):word => left +% right
fragment Select(syntax arg)
  return sum(arg)
pub fn run():word
  expand Select((sum(2)))
"""
        run = request('run', path='call.vive', source=source, entry='run')
        self.assertEqual(run['observation']['result'], 16)
        injected = source.replace('sum(arg)', 'sum arg').replace('sum(2)', '2,3')
        with self.assertRaises(Diagnostic):
            request('run', path='call.vive', source=injected, entry='run')

    def test_unknown_binding_is_a_located_cli_refusal(self):
        path = self.copy()
        path.write_text(path.read_text() + BAD)
        result = subprocess.run([HERE.parents[2]/'vive', 'check', path], text=True, capture_output=True)
        self.assertEqual((result.returncode, result.stdout), (2, ''))
        diagnostic = json.loads(result.stderr)['diagnostic']
        self.assertEqual(Path(diagnostic['source']), path)
        self.assertEqual(diagnostic['line'], len(path.read_text().splitlines()))

    def test_forwarded_names_follow_the_declared_order_and_types(self):
        for expr, reason in [
                ('c.add(.., delta:2, delta:1)', 'unique names'),
                ('c.mix(n, right:2, delta:1)', 'declaration order'),
                ('c.add(.., delta:missing)', 'missing'),
                ('c.add(.., delta:8)', 'outside'),
                ('c.add(.., delta:true)', 'bool'),
                ('c.hidden(n)', 'c.hidden'), ('add(n, 0)', 'add'),
                ('absent.identity(n)', 'absent.identity')]:
            text = BINDINGS.read_text() + f'pub fn wrong(n:c.Value):c.Value => {expr}\n'
            with self.subTest(expr=expr), self.assertRaises(Diagnostic) as caught:
                request('check', path=BINDINGS, source=text)
            self.assertIn(reason, caught.exception.message)

    def test_grouped_zero_initializes_one_input(self):
        source = """fn sum(n:word, k:word=3):word => n +% k
pub fn run():word
  x y := ..0
  return 10 *% sum((..0)) +% sum(..0) +% x +% y
"""
        got = request('run', path='zero.vive', source=source, entry='run')
        self.assertEqual(got['observation']['result'], 30)

    def test_quoted_group_and_named_override_differ_from_a_literal_fill(self):
        provider = """signature Flags `ready-now` other:bool
pub fn pick(..`true`:Flags):bool => `true`.`ready-now`
"""
        row, = request('signature', path='flags.vive', source=provider)['signatures']
        binding = next(call['text'] for call in row['calls'] if call['form'] == 'binding')
        source = provider + f"""pub fn run(..`true`:Flags):bool
  {binding}
  changed := pick(..`true`, `true`.`ready-now`: true)
  filled := pick(..true)
  return result != changed && changed == filled
"""
        run = request('run', path='flags.vive', source=source, entry='run', inputs=[False, True])
        self.assertEqual(run['observation']['result'], 1)

    def test_explicit_argument_keeps_the_ninth_target_input_in_place(self):
        names = ' '.join(f'p{i}' for i in range(1, 10))
        source = f'fn g(a {names}:word) => p8\npub fn f({names}:word):word => g(.., a:1)\n'
        run = request('run', path='many.vive', source=source, entry='f', inputs=list(range(9)))
        self.assertEqual(run['observation']['result'], 7)

    def test_dependency_edits_invalidate_the_context_and_editor_revision(self):
        path = self.copy()
        original = path.read_bytes()
        revision = edit.inspect(path, 'plus')['revision']
        before = context.inspect(path, 'chained', dependencies=True)
        functions = before['functions']
        self.assertEqual(functions['chained']['body'], '=> b.plus(..)')
        self.assertEqual(functions['bridge.vive::plus']['body'], '=> c.add(.., delta:1)')
        target = path.with_name('contracts.vive')
        api = request('api', path=path)
        target.write_text(target.read_text().replace('n + delta', 'delta + n'))
        after = context.inspect(path, 'chained', dependencies=True)
        self.assertNotEqual(before['revision'], after['revision'])
        self.assertEqual(after['functions']['contracts.vive::add']['body'], '=> delta + n')
        self.assertEqual(request('api', path=path), api)
        with self.assertRaises(edit.EditError) as stale:
            edit.apply(path, 'plus', revision, '=> n')
        self.assertEqual(stale.exception.code, 'E_STALE')
        with self.assertRaises(edit.EditError) as missing:
            edit.inspect(path, 'b.plus')
        self.assertEqual(missing.exception.code, 'E_ENTRY')
        self.assertEqual(path.read_bytes(), original)

    def test_target_edits_preserve_error_origin_and_require_current_input_names(self):
        path = self.copy()
        target = path.with_name('contracts.vive')
        original = target.read_text()
        target.write_text(original.replace('n + delta', 'absent'))
        with self.assertRaises(Diagnostic) as caught:
            request('check', path=path)
        self.assertEqual(Path(caught.exception.token.source), target)
        for formal in ('n', 'delta'):
            text = 'add(n delta:Value):Value => n + delta'
            target.write_text(original.replace(text, text.replace(formal, 'renamed')))
            with self.assertRaises(Diagnostic) as caught:
                request('check', path=path)
            self.assertIn('renamed', caught.exception.message)

    def test_alias_and_location_changes_preserve_nominal_roles(self):
        path = self.copy()
        path.write_text(path.read_text().replace('as c\n', 'as other\n').replace('c.', 'other.'))
        self.assertEqual(contracts(path, 'contracts', 'other'), contracts(BINDINGS, 'contracts'))
