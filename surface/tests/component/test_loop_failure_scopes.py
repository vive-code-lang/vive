"""The internal loop probe cannot bypass the normal gate or custody recheck."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.failure_scopes import probe, walk
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.ownership import check_ownership
from surface.compiler.shared import emit_shared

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
    return CoreLibrary(BASE / 'provider.vive', dict(procedures=procs, nominals=[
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

    def test_both_policies_return_only_fully_rechecked_ordinary_nodes(self):
        for policy in ('keep', 'replace'):
            value = checked(source(policy))
            self.assertTrue(value.failure_scope_report['loop_scope'])
            self.assertTrue(value.failure_scope_report['experimental'])
            self.assertFalse(value.failure_scope_report['public_admission'])
            self.assertTrue(value.failure_scope_report['ordinary_custody_rechecked'])
            self.assertEqual(value.failure_scope_report['marked_owners'], 2)
            self.assertGreater(value.failure_scope_report['failure_sites'], 0)
            self.assertFalse(any(n.kind == 'failure_scope' for f in value.functions.values() for n in walk(f.body)))
            check_ownership(deepcopy(value))
            for entry in ('run', 'early'):
                for text, mapping in (Emitter(value).program_export(entry), emit_shared(value, entry)):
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
        self.assertTrue(value.failure_scope_report['ordinary_custody_rechecked'])
        for emitted, _ in (Emitter(value).program_export('run'), emit_shared(value, 'run')):
            self.assertIn('call close_reader ', emitted)
        check_ownership(deepcopy(value))

    def test_ordinary_explicit_controls_keep_exact_emission(self):
        for policy in ('keep', 'replace'):
            text = (HERE / ('manual-' + policy + '.vive')).read_text()
            ordinary = probe(text, library(), source_name='reader.vive')
            internal = checked(text)
            self.assertEqual(ordinary.api(), internal.api())
            self.assertEqual(Emitter(ordinary).program_export('run'), Emitter(internal).program_export('run'))
            self.assertEqual(emit_shared(ordinary, 'run'), emit_shared(internal, 'run'))


if __name__ == '__main__':
    unittest.main()
