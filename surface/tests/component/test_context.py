"""Checked context follows selected bodies, direct signatures and their visible types."""
import json
import subprocess
import unittest

from surface.tests.fixtures.packages import ROOT, workspace
from surface.tools import context, edit
from surface.tools.native_frontend import Diagnostic

SOURCE = '''module context
pub domain Count = 0..=7
domain Tiny = 0..=1
pub domain Code = 0..=7
pub domain Unrelated = 0..=99
pub variant Report = Good count:Count | Bad code:Code derive copy forget

fn inc(n:Count):Count => n + 1

fn choose(flag:bool, n:Count):Report
  if flag return Good(inc(Count(Tiny(n)))?)
  return Bad(0)

pub fn other(n:Unrelated):Unrelated => n
pub fn run(flag:bool, n:Count):Report => choose(flag,n)?
'''


class FunctionContext(unittest.TestCase):
    def setUp(self):
        self.path = self.enterContext(workspace()) / 'context.vive'
        self.path.write_text(SOURCE)

    def test_selected_body_exposes_its_checked_conversion_and_direct_callees(self):
        result = context.inspect(self.path, 'choose')
        self.assertEqual(set(result['functions']), {'choose', 'inc'})
        self.assertEqual(result['domains'], {'Count': {'bounds': [0, 7]}, 'Tiny': {'bounds': [0, 1]},
                                             'Code': {'bounds': [0, 7]}})
        report, = result['nominals']
        self.assertEqual([(a['name'], a['payload'][0]['name']) for a in report['alternatives']],
                         [('Good', 'Count'), ('Bad', 'Code')])
        self.assertEqual(result['functions']['inc']['parameters'], [['n', 'Count', 'read']])
        self.assertEqual(result['functions']['choose']['calls'], ['inc'])
        self.assertEqual(result['callers'], ['run'])
        self.assertEqual(result['omitted_functions'], 2)
        self.assertNotIn('n + 1', result['functions']['inc']['body'])
        self.assertIn('Tiny(n)', result['functions']['choose']['body'])

    def test_expansion_exposes_body_types_only_when_the_body_is_visible(self):
        shallow = context.inspect(self.path, 'run')
        self.assertNotIn('Tiny', shallow['domains'])
        result = context.inspect(self.path, 'run', dependencies=True)
        self.assertEqual(result, context.inspect(self.path, 'run', ['choose', 'inc']))
        self.assertEqual(set(result['functions']), {'run', 'choose', 'inc'})
        for name, row in result['functions'].items():
            start, end = edit.body_span(SOURCE, name)
            self.assertEqual(row['body'], SOURCE[start:end])
        self.assertIn('Tiny', result['domains'])
        self.assertNotIn('Unrelated', result['domains'])

    def test_shared_callee_is_expanded_once(self):
        self.path.write_text('''fn leaf(n:word):word => n
fn left(n:word):word => leaf(n)?
fn right(n:word):word => leaf(n)?
pub fn run(n:word):word => left(n)? + right(n)?
''')
        functions = context.inspect(self.path, 'run', dependencies=True)['functions']
        self.assertEqual(set(functions), {'run', 'left', 'right', 'leaf'})
        self.assertEqual(functions['leaf']['body'], '=> n')

    def test_body_only_variant_keeps_equal_layout_payloads_distinct(self):
        self.path.write_text('''pub domain A = 0..=3
domain B = 0..=3
domain Narrow = 0..=1
variant Event = X value:A | Y value:B derive copy forget

pub fn run(flag:bool, a:A):A
  event:Event := if flag then X(a) else Y(B(a))
  match event
    X(v) => return A(Narrow(v))
    Y(v) => return A(v)
''')
        result = context.inspect(self.path, 'run')
        event, = result['nominals']
        self.assertEqual(event['name'], 'Event')
        self.assertEqual([arm['payload'][0]['name'] for arm in event['alternatives']], ['A', 'B'])
        self.assertEqual(result['domains']['Narrow'], {'bounds': [0, 1]})

    def test_result_helper_keeps_caller_bodies_out_of_scope(self):
        path = ROOT / 'surface/tests/parameters/checked.vive'
        result = context.inspect(path, 'join')
        self.assertEqual(set(result['functions']), {'join'})
        self.assertEqual(result['domains'], {'N': {'bounds': [0, 3]}})
        self.assertEqual([n['name'] for n in result['nominals']], ['Report', 'Result'])
        self.assertEqual(result['callers'], ['combine', 'copy', 'nested'])

    def test_checked_cleanup_and_access_modes_keep_the_reader_opaque(self):
        path = ROOT / 'surface/tests/context/scoped-recovery/reader.vive'
        result = context.inspect(path, 'worker')
        functions = result['functions']
        targets = {name.split('::')[-1]: name for name in functions['worker']['calls']}
        self.assertEqual(functions[targets['read_reader']]['parameters'], [['owner', 'Reader', 'edit']])
        self.assertEqual(functions[targets['close_reader']]['parameters'], [['owner', 'Reader', 'take']])
        self.assertEqual(result['callers'], ['fallback_trap', 'run'])
        reader = next(n for n in result['nominals'] if n['name'] == 'Reader')
        self.assertTrue(reader['resource'])
        self.assertFalse(reader['constructible'])
        self.assertEqual(reader['fields'], [])
        relay = ROOT / 'surface/tests/context/custody/reader.vive'
        functions = context.inspect(relay, 'relay', dependencies=True)['functions']
        self.assertEqual(set(functions), {'relay'})
        self.assertEqual(functions['relay']['parameters'], [['h', 'Reader', 'edit']])

    def test_task_observation_slots_remain_internal(self):
        tasks = ROOT / 'surface/spec/examples/tasks.vive'
        self.assertFalse(context.inspect(tasks, 'norm3', dependencies=True).get('nominals'))

    def test_unknown_selection_or_expansion_refuses(self):
        for entry, expand in [('absent', []), ('run', ['absent'])]:
            with self.subTest(entry=entry, expand=expand), self.assertRaises(edit.EditError):
                context.inspect(self.path, entry, expand)

    def test_unrelated_edit_refreshes_the_revision_and_invalid_source_has_no_reply(self):
        command = [ROOT / 'vive', 'context', self.path, '--entry', 'choose']
        before = json.loads(subprocess.check_output(command))
        self.assertEqual(self.path.read_text(), SOURCE)
        self.path.write_text(SOURCE + '# unrelated edit\n')
        after = context.inspect(self.path, 'choose')
        self.assertNotEqual(before['revision'], after['revision'])
        self.assertEqual(before['functions'], after['functions'])
        self.path.write_text(SOURCE.replace('Unrelated => n', 'Unrelated => missing'))
        with self.assertRaises(Diagnostic):
            context.inspect(self.path, 'choose')
        failed = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(failed.returncode, 2)
        self.assertEqual(failed.stdout, '')
        self.assertEqual(json.loads(failed.stderr)['diagnostic']['code'], 'S_NAME')


if __name__ == '__main__':
    unittest.main()
