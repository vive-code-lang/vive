"""Private incoming-duty contracts independent of the generated Core text."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Provider
from surface.tests.native import Diagnostic, check as check_source, export
from surface.tests.native import load, request
from surface.tests.fixtures.operations import emit_unit, operation_contract
from surface.tools.context import describe

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT/'surface/tests/operations/retire'
SOURCE = (HERE/'candidate.vive').read_text()
PROVIDER = ROOT/'core/bench/resource/owned-read/protocol.vive'


def interface():
    view = {'kind': 'slice', 'element': {'kind': 'word'}}
    return dict(nominals=[dict(name='Ready', params=[], anchor=view, anchorView=view,
        constructible=False, fields=[], hostOwned=False, resource=False)],
        procedures=[dict(name='close_ready', params=[], keyParams=[], orderParams=[], formals=[
            dict(name='slot', ty=view, loanFrom=None, entry=True, ok=True, err=True),
            dict(name='ready', ty=dict(kind='nominal', name='Ready', arguments=[]),
                 loanFrom='slot', entry=True, ok=False, err=False)])])


def check(source=SOURCE, data=None):
    return check_source(source, Provider(PROVIDER, data if data is not None else interface()))


class OperationUnits(unittest.TestCase):
    def refused(self, source, code, text, data=None):
        with self.assertRaises(Diagnostic) as caught:
            check(source, data)
        self.assertEqual(caught.exception.code, code)
        self.assertIn(text, str(caught.exception))

    def test_frozen_sources_preserve_private_and_host_boundary(self):
        for file in ('candidate.vive', 'candidate-trap.vive', 'candidate-values.vive'):
            checked = check((HERE/file).read_text())
            self.assertEqual(checked.api()['functions'], {})
            resources = describe(checked, 'retire')['resources']
            self.assertEqual(set(resources), {'Slot', 'Ready'})
            self.assertEqual(resources['Ready']['view_contract'], 'Slot')
            text, mapping = emit_unit(checked, 'retire')
            self.assertIn('private proc surface_retire', text)
            self.assertIn('duty:Ready@root', text)
            self.assertTrue(mapping)
            with self.assertRaises(Diagnostic) as caught:
                export(checked, 'retire')
            self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_emitted_name_selects_the_private_core_signature(self):
        for source, entry in ((HERE/'candidate.vive', 'retire'),
                              (HERE.parent/'split/forwarding-candidate.vive', 'finish')):
            with self.subTest(entry=entry), tempfile.TemporaryDirectory() as directory:
                unit = request('emit-core-unit', path=source, entry=entry, provider=PROVIDER, outputDir=directory)
                core = Path(directory)/'unit.vive'
                core.write_text(unit['core'])
                signature, = request('signature', path=core, entry=unit['core_entry'])['signatures']
                self.assertFalse(signature['public'])

    def test_parameter_order_and_source_names_do_not_choose_the_anchor(self):
        source = SOURCE.replace('view slot:Slot, take ready:Ready', 'take ready:Ready, view slot:Slot')
        source = source.replace('close_ready(slot,ready)', 'close_ready(ready,slot)')
        text, _ = emit_unit(check(source), 'retire')
        self.assertIn('call close_ready root duty', text)
        source = SOURCE.replace('retire(view slot:Slot, take ready:Ready)', 'retire(take task:Ready, view home:Slot)')
        source = source.replace('close_ready(slot,ready)', 'close_ready(home,task)')
        emit_unit(check(source), 'retire')
        data = interface()
        data['procedures'][0]['formals'].reverse()
        text, _ = emit_unit(check(SOURCE, data), 'retire')
        self.assertIn('call close_ready duty root', text)

    def test_consumption_is_required_once_on_every_return(self):
        for body, fragment in [('return Ok(0);', 'consume the live owner'),
            ('x:=close_ready(slot,ready); return close_ready(slot,ready);', 'already consumed'),
            ('if true { return Ok(0); } return close_ready(slot,ready);', 'consume the live owner')]:
            self.refused(SOURCE.replace('return close_ready(slot,ready);', body), 'S_RESOURCE', fragment)

    def test_real_trap_before_consumption_is_rejected_but_after_is_admitted(self):
        for expr in ('n+1', 'n-0', 'n*1', 'n/n', 'n%n', 'Done(n)'):
            body = f'n:Done:=0; n={expr}; return close_ready(slot,ready);'
            self.refused(SOURCE.replace('return close_ready(slot,ready);', body), 'S_RESOURCE', 'modeled trap')
        check((HERE/'candidate-trap.vive').read_text())

    def test_terminal_operand_settles_the_duty_before_its_operator(self):
        for expr in ('n + close_ready(slot,ready)?', 'Done(close_ready(slot,ready)?)'):
            body = f'n:Done:=0; value:Done:={expr}; return Ok(value);'
            emit_unit(check(SOURCE.replace('return close_ready(slot,ready);', body)), 'retire')

    def test_pending_duty_rejects_a_guarded_bit_operation_at_its_source(self):
        body = 'n:Bits:=0; n=~n; return close_ready(slot,ready);'
        source = SOURCE.replace('module retire;', 'module retire; domain Bits=0..10;')
        source = source.replace('return close_ready(slot,ready);', body)
        with self.assertRaises(Diagnostic) as caught:
            emit_unit(check(source), 'retire')
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        at = caught.exception.token
        self.assertEqual(source.splitlines()[at.line-1][at.column-1], '~')
        emit_unit(check(source.replace('0..10', '0..18446744073709551615')), 'retire')
        self.refused(source.replace('0..10', '-10..10').replace('~n', '-n'), 'S_RESOURCE', 'modeled trap')

    def test_literal_source_refusals(self):
        import json
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                check(case['source'])
            self.assertEqual(caught.exception.code, case['diagnostic'])

    def test_pending_values_are_range_checked_before_guard_elision(self):
        # Review holdout: a saved Result is copied on return without a later
        # payload guard, so the source checker must reject its bad literal now.
        source = SOURCE.replace('domain Done = 0..0;',
            'domain Done = 0..0; domain Small = 0..10;').replace(
            'retire(view slot:Slot, take ready:Ready) -> Result[Done,Done]',
            'retire(view slot:Slot, take ready:Ready) -> Result[Small,Done]')
        for value in (0, 10, 11):
            body = (f'early:Result[Small,Done]:=Ok({value}); '
                    'closed:=close_ready(slot,ready); return early;')
            candidate = source.replace('return close_ready(slot,ready);', body)
            if value <= 10:
                emit_unit(check(candidate), 'retire')
            else:
                self.refused(candidate, 'S_CONSTANT', 'outside domain Small')
        self.refused(source.replace('return close_ready(slot,ready);',
            'n:Small:=11; closed:=close_ready(slot,ready); return Ok(n);'),
            'S_CONSTANT', 'outside domain Small')

    def test_tail_loop_does_not_invent_a_consumed_fallthrough(self):
        self.refused(SOURCE.replace('return close_ready(slot,ready);',
            'while true { return close_ready(slot,ready); }'),
            'S_RETURN', 'without returning')

    def test_no_other_call_or_propagation_can_abandon_a_pending_duty(self):
        helper = '\nhelper()->Done { return 0; }\n'
        self.refused(SOURCE.replace('return close_ready(slot,ready);',
            'n:=helper(); return close_ready(slot,ready);')+helper, 'S_RESOURCE', 'only the checked terminal')
        self.refused(SOURCE.replace('return close_ready(slot,ready);',
            'r:Result[Done,Done]:=Err(0); n:=r?; return close_ready(slot,ready);'),
            'S_RESOURCE', 'propagation can abandon')
        data = interface()
        data['procedures'].append(dict(name='probe', params=[], keyParams=[], orderParams=[], formals=[
            dict(name='value', ty={'kind': 'word'}, loanFrom=None, entry=False, ok=True, err=True)]))
        self.refused(SOURCE.replace('return close_ready(slot,ready);',
            'n:=probe(); return close_ready(slot,ready);')+'\nprobe()->Result[Done,Done];',
            'S_RESOURCE', 'only the checked terminal', data)

    def test_duty_and_view_are_not_copyable_constructible_or_public(self):
        for body in ('alias:=ready; return close_ready(slot,ready);',
                     'alias:=slot; return close_ready(slot,ready);',
                     'ready=0; return close_ready(slot,ready);'):
            self.refused(SOURCE.replace('return close_ready(slot,ready);', body), 'S_RESOURCE', 'owner')
        self.refused(SOURCE.replace('resource Slot;', 'pub resource Slot;'), 'S_OPERATION', 'private')
        for declaration in ('retire(view', 'close_ready(view'):
            self.refused(SOURCE.replace(declaration, 'pub ' + declaration), 'S_VISIBILITY', 'private')

    def test_wrong_roles_extra_roots_and_missing_bindings_refuse(self):
        self.refused(SOURCE.replace('close_ready(slot,ready);\n}', 'close_ready(ready,slot);\n}'),
                     'S_TYPE', 'incompatible contracts Ready and Slot')
        self.refused(SOURCE.replace('retire(view slot:Slot,', 'retire(view other:Slot, view slot:Slot,'),
                     'S_OPERATION', 'one explicit view')
        self.refused(SOURCE.replace('resource Slot;', 'resource Slot; resource Unknown;'),
                     'S_OPERATION', 'exact checked terminal')
        self.refused(SOURCE.replace('close_ready', 'fixture_ready'), 'S_OPERATION', 'public declaration')

    def test_retained_duties_wide_results_or_alternate_roots_are_not_terminals(self):
        for mutation in ('retained-error', 'root-error', 'different-root', 'constructible', 'finite'):
            data = interface()
            if mutation == 'retained-error': data['procedures'][0]['formals'][1]['err'] = True
            elif mutation == 'root-error': data['procedures'][0]['formals'][0]['err'] = False
            elif mutation == 'different-root': data['procedures'][0]['formals'][1]['loanFrom'] = 'other'
            elif mutation == 'constructible': data['nominals'][0]['constructible'] = True
            else: data['procedures'][0]['finiteDomains'] = {'T': ['f32', 'f64']}
            with self.subTest(mutation=mutation), self.assertRaises(Diagnostic) as caught:
                check(SOURCE, data)
            self.assertEqual(caught.exception.code, 'S_OPERATION')
        self.refused(SOURCE.replace('0..0', '0..1'), 'S_OPERATION', 'singleton')

    def test_context_reports_no_invented_finalizer(self):
        packet = describe(check(), 'retire')
        self.assertEqual(packet['resources'], {
            'Ready': {'trap_finalizer': None, 'role': 'pending duty', 'view_contract': 'Slot'},
            'Slot': {'trap_finalizer': None, 'role': 'retained view'}})
        self.assertEqual(set(packet['functions']), {'retire', 'close_ready'})

    def test_import_does_not_expose_a_private_duty_unit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root/'retire.vive').write_text(SOURCE + '\npub ping()->Bool{return true;}')
            path = root/'probe.vive'
            source = 'module probe; import retire; pub main()->Bool{return retire.ping();}'
            path.write_text(source)
            library = Provider(PROVIDER, interface())
            client = load(path, library)
            export(client, 'main')
            with self.assertRaises(Diagnostic) as caught:
                emit_unit(client, 'retire.retire')
            self.assertEqual(caught.exception.code, 'S_OPERATION')
            with self.assertRaises(Diagnostic) as caught:
                load(path, library, source=source.replace('retire.ping()', 'retire.retire()'))
            self.assertEqual(caught.exception.code, 'S_VISIBILITY')

    def test_unknown_unit_entries_fail_structurally(self):
        unit = check()
        for entry, code in (('missing', 'S_OPERATION'), ('close_ready', 'S_OPERATION'), (None, 'S_ENTRY')):
            with self.subTest(entry=entry):
                with self.assertRaises(Diagnostic) as caught:
                    emit_unit(unit, entry)
                self.assertEqual(caught.exception.code, code)

    def test_unit_name_cannot_capture_a_public_provider_or_host_entry(self):
        for name in ('retire', 'export'):
            data = interface()
            data['procedures'].append(dict(name='surface_retire', params=[], keyParams=[],
                orderParams=[], formals=[]))
            with self.subTest(name=name), self.assertRaises(Diagnostic) as caught:
                emit_unit(check(SOURCE.replace('retire(', name+'('), data), name)
            self.assertEqual(caught.exception.code, 'S_OPERATION')
            self.assertIn('collides', str(caught.exception))



if __name__ == '__main__':
    unittest.main()
