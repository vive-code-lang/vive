"""Marked loop profiles enforce custody on each continuing and terminal edge."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, load
from surface.tests.component.test_failure_scope_experiment import exports, probe

HERE = Path(__file__).parents[1] / 'resources/failure-scope/loops'
BASE = HERE.parents[1] / 'loops'


def library():
    def formal(name, ty, states):
        return dict(name=name, ty=ty, loanFrom=None, **dict(zip(('entry', 'ok', 'err'), states)))
    owner = dict(kind='nominal', name='Reader', arguments=[])
    procs = []
    for name, states in [('open_reader', (False, True, False)),
                         ('read_reader', (True, True, True)), ('close_reader', (True, False, False))]:
        procs.append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=[
            formal('resource', owner, states), formal('data', dict(kind='word'), (False, True, True))]))
    return Provider(BASE / 'provider.vive', dict(procedures=procs, nominals=[
        dict(name='Reader', params=[], resource=True, hostOwned=False, constructible=False, fields=[], anchor=None)]))


def source(policy='keep'):
    return (HERE / 'reader.vive.in').read_text().replace('@POLICY@', policy)


def checked(text):
    return probe(text, library(), experimental_loops=True, source_name='reader.vive')


class LoopFailureScopes(unittest.TestCase):
    def refusal(self, text, code):
        with self.assertRaises(Diagnostic) as caught:
            checked(text)
        self.assertEqual(caught.exception.code, code, str(caught.exception))
        return caught.exception

    def test_both_policies_check_custody_and_map_emitted_core_to_source(self):
        for policy in ('keep', 'replace'):
            value = checked(source(policy))
            self.assertTrue(value.observation['failure_scope_report']['loop_scope'])
            self.assertTrue(value.observation['failure_scope_report']['experimental'])
            self.assertFalse(value.observation['failure_scope_report']['public_admission'])
            self.assertTrue(value.observation['failure_scope_report']['ownership_checked'])
            self.assertEqual(value.observation['failure_scope_report']['marked_owners'], 2)
            self.assertGreater(value.observation['failure_scope_report']['failure_sites'], 0)
            for entry in ('run', 'early'):
                for text, mapping in exports(value, entry):
                    if entry == 'run':
                        self.assertIn('call read_reader ', text)
                    self.assertIn('call close_reader ', text)
                    self.assertTrue(mapping)
                    self.assertTrue(all(m.get('source') == 'reader.vive' for m in mapping))

    def test_older_internal_module_flags_keep_their_original_loop_gate(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'reader.vive'
            path.write_text(source())
            for options in ({'experimental_failure_scopes': True}, {'experimental_module_failure_scopes': True}):
                with self.subTest(options=options), self.assertRaises(Diagnostic) as caught:
                    load(path, library(), **options)
                self.assertEqual(caught.exception.code, 'S_SCOPE')
                self.assertIn('loops', caught.exception.message)
        with self.assertRaises(Diagnostic) as caught:
            probe(source(), library())
        self.assertEqual(caught.exception.code, 'S_SCOPE')

    def test_custody_changes_on_each_loop_edge_still_refuse(self):
        start = source().index('  while i<limit')
        end = source().index('\n  done:=close_reader(h)?;', start)
        for label, body in [
            ('back', 'i=i+1; done:=close_reader(h);'),
            ('break', 'done:=close_reader(h); break;'),
            ('continue', 'done:=close_reader(h); continue;'),
            ('copy', 'copy:=h; i=i+1;'),
            ('acquire', 'match open_reader(){Ok(inner)=>{done:=close_reader(inner);}Err(_)=>{}} i=i+1;'),
        ]:
            text = source()[:start] + '  while i<limit {' + body + '}' + source()[end:]
            with self.subTest(edge=label):
                self.refusal(text, 'S_RESOURCE')

    def test_marker_acquisition_within_loop_and_second_marker_refuse(self):
        text = source().replace('  using keep h:=open_reader();\n', '', 1).replace(
            '  while i<limit && ready(value,mode) {',
            '  while i<limit && ready(value,mode) { using keep h:=open_reader();', 1)
        self.assertIn('inside a loop', self.refusal(text, 'S_SCOPE').message)
        text = source().replace('  i:Count:=0;', '  using keep extra:=open_reader();\n  i:Count:=0;', 1)
        self.assertIn('one marked acquisition', self.refusal(text, 'S_SCOPE').message)

    def test_success_abandonment_nested_propagation_and_mixed_policy_refuse(self):
        self.refusal(source().replace('  done:=close_reader(h)?;\n  return Ok(total);',
                                      '  return Ok(total);', 1), 'S_RESOURCE')
        self.refusal(source().replace('v:=read_reader(h)?;', 'v:=Byte(read_reader(h)?);'), 'S_SCOPE')
        text = source().replace('  i:Count:=0;', '  using replace extra:=open_reader();\n  i:Count:=0;', 1)
        self.refusal(text, 'S_SCOPE')

    def test_incoming_public_and_pending_owners_stay_outside_this_probe(self):
        self.refusal(source().replace('pub run(limit:Count', 'run(edit parent:Reader,limit:Count'), 'S_SCOPE')
        error = self.refusal(source().replace('resource Reader using', 'pub resource Reader using'), 'S_SCOPE')
        self.assertLess(error.token.line, 12)
        # This invalid synchronous facade fails the existing pending-operation
        # binding before the scope planner can supply synchronous cleanup.
        self.refusal(source().replace('resource Reader using close_reader;', 'resource Reader;'), 'S_OPERATION')

    def test_binding_hygiene_and_explicit_error_return_inside_loop(self):
        text = source().replace('  i:Count:=0;', '  __vive_scope_0:Code:=0;\n  i:Count:=0;', 1)
        text = text.replace('    i=i+1;', '    if i==1 { return Err(__vive_scope_0); }\n    i=i+1;', 1)
        value = checked(text)
        self.assertTrue(value.observation['failure_scope_report']['ownership_checked'])
        for emitted, _ in exports(value, 'run'):
            self.assertIn('call close_reader ', emitted)

    def test_ordinary_explicit_controls_keep_exact_emission(self):
        for policy in ('keep', 'replace'):
            text = (HERE / ('manual-' + policy + '.vive')).read_text()
            ordinary = probe(text, library(), source_name='reader.vive')
            internal = checked(text)
            self.assertEqual(ordinary.api(), internal.api())
            self.assertEqual(exports(ordinary, 'run'), exports(internal, 'run'))


if __name__ == '__main__':
    unittest.main()
