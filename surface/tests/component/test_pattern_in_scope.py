"""Source-only checks of the independently frozen same-function contract.

Base6e5e919bb, budgets e2a2587f9 and additions e7a1f0930 are literal oracles.
The retained Reader declaration capture is not fresh provider/Core admission.
Manual Reference/native histories and R07's genuine VariantCall are separate
qualification gates; this module never launches a provider or target process.
"""
from copy import deepcopy
import gzip
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.failure_scopes import _Parser, probe, walk
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.ownership import check_ownership
from surface.compiler.shared import emit_shared


ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/pattern-in-scope'
OLD = ROOT / 'surface/tests/pattern-scope-composition'
ENGINES = ('load', 'probe')


def packet(relative):
    return json.loads((HERE / relative).read_text())


class PatternInScope(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        receipt = json.loads(gzip.decompress((ROOT /
            'docs/research/results/surface-count-resource/prerequisites.json.gz').read_bytes()))
        cls.reader = json.loads(next(row['stdout'] for row in receipt['commands']
            if row['label'] == 'legacy-provider-snapshot'))['interface']
        cls.base = packet('cases.json')
        cls.api = packet('api.json')
        cls.additions = packet('additions/cases.json')
        cls.addition_apis = {row['shape']: row for row in packet('additions/api.json')['shapes']}
        cls.refusals = packet('refusals.json')
        cls.budgets = packet('budgets.json')

    def setUp(self):
        for name in ('subprocess.Popen', 'surface.compiler.core_interface.read_projection'):
            guard = patch(name, side_effect=AssertionError('Source-only test launched a provider/process'))
            guard.start()
            self.addCleanup(guard.stop)

    def library(self):
        return CoreLibrary(HERE / 'provider.vive', deepcopy(self.reader))

    def checked(self, relative, engine='load'):
        path = HERE / relative
        if engine == 'load':
            return load(path, self.library())
        return probe(path.read_text(), self.library(), source_name=path.name)

    def checked_text(self, source, engine):
        if engine == 'probe':
            return probe(source, self.library(), source_name='candidate.vive')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'candidate.vive'
            path.write_text(source)
            return load(path, self.library())

    def assert_json(self, actual, expected):
        # JSON equality distinguishes bool/int instead of Python's True == 1.
        self.assertEqual(json.dumps(actual, sort_keys=True, separators=(',', ':')),
                         json.dumps(expected, sort_keys=True, separators=(',', ':')))

    def assert_ordinary(self, checked):
        self.assertIs(checked._ownership_validated, True)
        self.assertIs(checked.failure_scope_report['ordinary_custody_rechecked'], True)
        for fn in checked.functions.values():
            self.assertEqual(len(fn.bindings), len({id(binding) for binding in fn.bindings}))
            self.assertFalse(any(node.kind in ('pattern_bind', 'failure_scope') for node in walk(fn.body)))
        # Replaying complete ordinary custody supplies no prospective callback.
        check_ownership(deepcopy(checked))

    def assert_emitters(self, checked, entries):
        for entry in entries:
            for style, emit in (('inline', lambda: Emitter(checked).program_export(entry)),
                                ('shared', lambda: emit_shared(checked, entry))):
                with self.subTest(entry=entry, style=style):
                    text, mapping = emit()
                    self.assertIsInstance(text, str)
                    self.assertIn('call close_reader ', text)
                    self.assertIsInstance(mapping, list)
                    self.assertTrue(mapping)

    def assert_refusal(self, relative, expected, engine):
        with self.assertRaises(Diagnostic) as caught:
            self.checked(relative, engine)
        diagnostic = caught.exception
        self.assert_cause(diagnostic, expected)

    def assert_cause(self, diagnostic, expected):
        self.assertEqual(diagnostic.code, expected['code'])
        for field, attribute in (('line', 'line'), ('column', 'column'), ('token_text', 'text')):
            if field in expected:
                self.assertEqual(getattr(diagnostic.token, attribute), expected[field])

    def test_review_named_source_sum_stays_outside_result_only_mixed_profile(self):
        # Independently selected before adding the implementation's ResultType
        # guard. The explicit-match control validates the real Reader binding;
        # this is a Source sum, not a fabricated or missing VariantCall provider.
        source = '''module review_named_sum;
pub domain Byte = 0..63;
pub domain Code = 0..63;
domain Done = 0..0;
resource Reader using close_reader;
open_reader() -> Result[Reader,Code];
close_reader(take h:Reader) -> Result[Done,Code];
sum Reply { Got(Byte), Nope(Code) }
choose(flag:Bool) -> Reply {
  if flag { return Got(7); }
  return Nope(0);
}
pub run(flag:Bool) -> Result[Byte,Code] {
  using keep h := open_reader();
  Got(v) := choose(flag) else { return Err(0); }
  done := close_reader(h)?;
  return Ok(v);
}
'''
        old = '''  Got(v) := choose(flag) else { return Err(0); }
  done := close_reader(h)?;
  return Ok(v);'''
        explicit = '''  match choose(flag) {
    Got(v) => {
      done := close_reader(h)?;
      return Ok(v);
    }
    Nope(_) => { return Err(0); }
  }'''
        self.assertEqual(source.count(old), 1)
        for engine in ENGINES:
            with self.subTest(engine=engine):
                ordinary = self.checked_text(source.replace(old, explicit), engine)
                self.assert_ordinary(ordinary)
                self.assert_emitters(ordinary, ('run',))
                with self.assertRaises(Diagnostic) as caught:
                    self.checked_text(source, engine)
                self.assert_cause(caught.exception, dict(code='S_SCOPE', token_text='Got', line=15, column=3))

    def test_review_imported_mixed_function_is_not_mistaken_for_root_definition(self):
        worker = (HERE / 'sources/pattern/keep.vive').read_text()
        self.assertEqual(worker.count('module pattern_scope_local;'), 1)
        worker = worker.replace('module pattern_scope_local;', 'module worker;')
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'worker.vive').write_text(worker)
            entry = root / 'entry.vive'
            entry.write_text('''module entry;
import worker as w;
pub run(work_code:w.Code) -> Result[w.Byte,w.Code] { return w.run(work_code); }
''')
            with self.assertRaises(Diagnostic) as caught:
                load(entry, self.library())
            self.assert_cause(caught.exception, dict(code='S_SCOPE', token_text='Ok', line=13, column=3))
            self.assertEqual(caught.exception.token.source, 'worker.vive')

    def test_review_root_mixed_function_can_use_imported_unmarked_pattern_helper(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'helpers.vive').write_text('''module helpers;
pub domain Byte = 0..63;
pub domain Code = 0..63;
choose(flag:Bool) -> Result[Byte,Code] {
  if flag { return Ok(7); }
  return Err(0);
}
pub guard(flag:Bool) -> Result[Byte,Code] {
  Ok(value) := choose(flag) else { return Err(0); }
  return Ok(value);
}
''')
            entry = root / 'entry.vive'
            entry.write_text('''module entry;
import helpers as dep;
pub domain Code = 0..63;
domain Done = 0..0;
resource Reader using close_reader;
open_reader() -> Result[Reader,Code];
close_reader(take h:Reader) -> Result[Done,Code];
pub run(flag:Bool) -> Result[dep.Byte,Code] {
  using keep owner := open_reader();
  Ok(v) := dep.guard(flag) else { return Err(0); }
  done := close_reader(owner)?;
  return Ok(v);
}
''')
            checked = load(entry, self.library())
            self.assertIn('helpers.guard', checked.calls['run'])
            self.assertEqual(checked.calls['helpers.guard'], {'helpers.choose'})
            self.assertIn('value', {binding.name for binding in checked.functions['helpers.guard'].bindings})
            self.assert_ordinary(checked)
            self.assert_emitters(checked, ('run',))

    def test_review_explicit_reader_targets_keep_old_match_profile_but_not_new_mix(self):
        # Zero type arguments still select genuine explicit Core targets using
        # the existing complete Reader capture. Missing-library is not a cause.
        replacements = (
            ('open_reader() -> Result[Reader,Code];',
             'open_reader() -> Result[Reader,Code] = open_reader;'),
            ('read_reader(edit h:Reader) -> Result[Byte,Code];',
             'read_reader(edit h:Reader) -> Result[Byte,Code] = read_reader;'),
            ('close_reader(take h:Reader) -> Result[Done,Code];',
             'close_reader(take h:Reader) -> Result[Done,Code] = close_reader;'),
        )
        sources = {}
        for treatment in ('match', 'pattern'):
            source = (HERE / f'sources/{treatment}/keep.vive').read_text()
            for old, new in replacements:
                self.assertEqual(source.count(old), 1)
                source = source.replace(old, new)
            sources[treatment] = source
        for engine in ENGINES:
            with self.subTest(engine=engine):
                ordinary = self.checked_text(sources['match'], engine)
                self.assertEqual(set(ordinary.core_instances), {'open_reader', 'read_reader', 'close_reader'})
                self.assert_ordinary(ordinary)
                self.assert_emitters(ordinary, ('run', 'fallback_trap'))
                with self.assertRaises(Diagnostic) as caught:
                    self.checked_text(sources['pattern'], engine)
                self.assert_cause(caught.exception,
                                  dict(code='S_SCOPE', token_text='open_reader', line=12, column=19))

    def test_review_consuming_rhs_keeps_old_match_profile_but_not_new_mix(self):
        # Admission-only retained-RHS boundary, selected before execution.
        # Taking close settles h on both outcomes; ordinary custody is valid.
        source = '''module review_taking_rhs;
pub domain Byte = 0..63;
pub domain Code = 0..63;
domain Done = 0..0;
resource Reader using close_reader;
open_reader() -> Result[Reader,Code];
close_reader(take h:Reader) -> Result[Done,Code];
pub run() -> Result[Byte,Code] {
  using keep h := open_reader();
  Ok(_) := close_reader(h) else { return Err(0); }
  return Ok(0);
}
'''
        old = '''  Ok(_) := close_reader(h) else { return Err(0); }
  return Ok(0);'''
        explicit = '''  match close_reader(h) {
    Ok(_) => { return Ok(0); }
    Err(_) => { return Err(0); }
  }'''
        self.assertEqual(source.count(old), 1)
        for engine in ENGINES:
            with self.subTest(engine=engine):
                ordinary = self.checked_text(source.replace(old, explicit), engine)
                self.assert_ordinary(ordinary)
                self.assert_emitters(ordinary, ('run',))
                with self.assertRaises(Diagnostic) as caught:
                    self.checked_text(source, engine)
                self.assert_cause(caught.exception,
                                  dict(code='S_SCOPE', token_text='close_reader', line=10, column=12))

    def test_frozen_sources_and_manual_history_cohorts_stay_distinct(self):
        self.assertEqual(len(self.base['cases']), 16)
        self.assertEqual(self.base['policies'], ['keep', 'replace'])
        self.assertEqual(len(self.additions['cases']), 20)
        self.assertEqual({row['id'] for row in self.additions['shapes']},
                         {'err-tag', 'discard', 'local-result', 'bool-payload',
                          'different-errors', 'recover-after-close', 'prefix'})
        # Preservation hashes precede these additions and are not compiler answers.
        preserved = packet('additions/preservation.json')['files']
        self.assertEqual(len(preserved), 17)
        for row in preserved:
            with self.subTest(source=row['path']):
                raw = (HERE / row['path']).read_bytes()
                blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
                self.assertEqual(blob, row['blob'])

    def test_base_pattern_match_and_helpers_check_exact_apis_and_both_emitters(self):
        for treatment, policies in self.base['sources'].items():
            for policy, relative in policies.items():
                for engine in ENGINES:
                    with self.subTest(treatment=treatment, policy=policy, engine=engine):
                        checked = self.checked(relative, engine)
                        self.assertEqual(len(checked.functions), self.api['check_literals'][treatment]['functions'])
                        self.assert_json(checked.api(), self.api['full'])
                        for entry, expected in self.api['selected'].items():
                            self.assert_json(checked.api(entry), expected)
                        self.assert_ordinary(checked)
                        self.assert_emitters(checked, ('run', 'fallback_trap'))

    def test_all_seven_additive_shapes_keep_full_selected_apis_and_lower(self):
        for shape in self.additions['shapes']:
            expected = self.addition_apis[shape['id']]
            for policy, treatments in shape['sources'].items():
                for treatment, relative in treatments.items():
                    for engine in ENGINES:
                        with self.subTest(shape=shape['id'], policy=policy,
                                          treatment=treatment, engine=engine):
                            checked = self.checked(relative, engine)
                            self.assertEqual(len(checked.functions), expected['check_literal']['functions'])
                            self.assert_json(checked.api(), expected['full'])
                            self.assert_json(checked.api('run'), expected['selected'])
                            self.assert_ordinary(checked)
                            self.assert_emitters(checked, ('run',))

    def test_frozen_reader_refusal_categories_and_authored_token_anchors(self):
        reader_cases = [row for row in self.refusals['cases'] if row['provider'] == 'reader']
        self.assertEqual(len(reader_cases), 9)
        # R07 needs genuine matched VariantCall metadata; no missing-library pass.
        separate = [row['id'] for row in self.refusals['cases'] if row['provider'] != 'reader']
        self.assertEqual(separate, ['R07-real-VariantCall'])
        for row in reader_cases:
            for engine in ENGINES:
                with self.subTest(case=row['id'], engine=engine):
                    self.assert_refusal(row['source'], row['expected'], engine)

    def test_initial_placement_exclusions_use_selected_causes(self):
        for row in packet('additions/placement.json')['exclusions']:
            for engine in ENGINES:
                with self.subTest(case=row['id'], engine=engine):
                    self.assert_refusal(row['source'], row['expected'], engine)

    def test_single_owner_and_taking_prefix_refusals_keep_ordinary_precedence(self):
        for row in packet('additions/admission.json')['cases']:
            for policy, relative in row['sources'].items():
                for engine in ENGINES:
                    with self.subTest(case=row['id'], policy=policy, engine=engine):
                        self.assert_refusal(relative, row['expected'], engine)

    def test_historical_c12_is_explicit_new_admission_without_rewriting_old_oracle(self):
        migration = self.refusals['historical_migration']
        historical = packet(migration['preserved_original_packet'])
        old_case = next(row for row in historical['cases'] if row['id'] == 'C12-same-function-mix')
        self.assertEqual(old_case['expected']['code'], 'S_SCOPE')
        self.assertEqual(old_case['expected']['admission'], 'refused')
        source = HERE / migration['preserved_source']
        self.assertEqual(source.read_bytes(), (OLD / old_case['source']).read_bytes())
        for engine in ENGINES:
            with self.subTest(engine=engine):
                checked = self.checked(migration['preserved_source'], engine)
                self.assertEqual(len(checked.functions), migration['candidate_expectation']['functions'])
                self.assertIn('v', {binding.name for binding in checked.functions['bad_same'].bindings})
                self.assert_ordinary(checked)
                self.assert_emitters(checked, ('via_plain', 'via_read'))

    def test_complete_final_ordinary_custody_cannot_be_replaced_by_private_planning(self):
        for engine in ENGINES:
            with self.subTest(engine=engine), patch.object(
                    Checked, '_validate_ownership', side_effect=RuntimeError('final ordinary custody sentinel')) as final:
                with self.assertRaisesRegex(RuntimeError, '^final ordinary custody sentinel$'):
                    self.checked('sources/pattern/keep.vive', engine)
                final.assert_called_once()

    def test_exact_8192_final_budget_admits_pattern_and_explicit_match(self):
        accepted = [row for row in self.budgets['cases'] if row['expected']['admission'] == 'checked']
        self.assertEqual(len(accepted), 4)
        for row in accepted:
            for engine in ENGINES:
                with self.subTest(case=row['id'], engine=engine):
                    self.assertEqual(len((HERE / row['source']).read_bytes()), row['count']['ASCII_bytes'])
                    checked = self.checked(row['source'], engine)
                    self.assertEqual(len(checked.functions), row['expected']['functions'])
                    self.assertEqual(checked.failure_scope_report['expanded_syntax_nodes'],
                                     row['expected']['final_expanded_nodes'])
                    self.assert_ordinary(checked)

    def test_first_over_budget_is_final_8193_not_a_parser_or_raw_snapshot_limit(self):
        from surface.compiler.failure_scopes import _Expand
        original_charge = _Expand.charge
        for row in self.budgets['cases']:
            if row['expected']['admission'] != 'refused':
                continue
            for engine in ENGINES:
                violations = []
                def charge(expansion, token):
                    try:
                        return original_charge(expansion, token)
                    except Diagnostic as diagnostic:
                        violations.append((expansion.count, diagnostic.code))
                        raise
                with self.subTest(case=row['id'], engine=engine), patch.object(_Expand, 'charge', charge):
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(row['source'], engine)
                    self.assertEqual(caught.exception.code, row['expected']['code'])
                    self.assertIn('failure-scope expansion', caught.exception.message)
                    self.assertEqual(violations, [(row['expected']['first_disallowed_node'], 'S_LIMIT')])

    def test_old_c17_raw_budget_still_refuses_before_any_snapshot_clone(self):
        with patch('surface.compiler.pattern_bindings.raw_clone',
                   side_effect=AssertionError('allocated an over-budget raw snapshot')) as clone:
            with self.assertRaises(Diagnostic) as caught:
                load(OLD / 'sources/budgets/raw-over/entry.vive', self.library())
            self.assertEqual(caught.exception.code, 'S_LIMIT')
            self.assertIn('pattern snapshots', caught.exception.message)
            clone.assert_not_called()

    def test_old_c18_private_helpers_still_pay_the_shared_final_scope_budget(self):
        path = OLD / 'sources/budgets/normalized-over/entry.vive'
        with self.assertRaises(Diagnostic) as caught:
            load(path, self.library())
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        self.assertIn('failure-scope expansion', caught.exception.message)
        # Only suppressing the named final charge admits this otherwise valid
        # control, so an unrelated parser/profile refusal cannot satisfy it.
        with patch('surface.compiler.failure_scopes._Expand.charge', return_value=None):
            checked = load(path, self.library())
        self.assert_ordinary(checked)


    def flat_scope(self, count, policy='keep'):
        source = (HERE / ('sources/pattern/' + policy + '.vive')).read_text()
        marker = '  using ' + policy + ' h := open_reader();\n'
        self.assertEqual(source.count(marker), 2)
        prefix = ''.join('  p%d := read_reader(h)?;\n' % n for n in range(count))
        return source.replace(marker, marker + prefix, 1)

    def test_flat_scope_refuses_generated_overflow_without_host_recursion(self):
        # Both raw forms remain inside the independently recorded input caps.
        for policy in ('keep', 'replace'):
            for count, tokens, raw_nodes in ((984, 8067, 3967), (999, 8187, 4027)):
                source = self.flat_scope(count, policy)
                parser = _Parser(source, source_name='candidate.vive')
                _, _, functions = parser.parse()
                self.assertEqual(len(parser.tokens) - 1, tokens)
                self.assertEqual(sum(1 for fn in functions.values() for _ in walk(fn.body)), raw_nodes)
                for engine in ENGINES:
                    with self.subTest(policy=policy, count=count, engine=engine):
                        with self.assertRaises(Diagnostic) as caught:
                            self.checked_text(source, engine)
                        self.assertEqual(caught.exception.code, 'S_LIMIT')
                        self.assertEqual(caught.exception.message,
                                         'failure-scope expansion exceeds 8192 syntax nodes')

    def test_flat_scope_keeps_near_limit_admission_and_slot_refusal(self):
        source = self.flat_scope(625)
        for engine in ENGINES:
            with self.subTest(engine=engine):
                checked = self.checked_text(source, engine)
                self.assertEqual(checked.failure_scope_report['expanded_syntax_nodes'], 8184)
                self.assertIs(checked._ownership_validated, True)
                self.assertIs(checked.failure_scope_report['ordinary_custody_rechecked'], True)
                check_ownership(checked)
                self.assert_json(checked.api(), self.api['full'])
                for emit in (lambda: Emitter(checked).program_export('run'),
                             lambda: emit_shared(checked, 'run')):
                    with self.assertRaises(Diagnostic) as caught:
                        emit()
                    self.assertEqual(caught.exception.record(), dict(code='S_LIMIT',
                        message='generated slot budget exceeded', line=1, column=1))

    def test_flat_scope_preserves_existing_first_overflow_span(self):
        for count, line, column in ((626, 646, 24), (900, 284, 3)):
            for engine in ENGINES:
                with self.subTest(count=count, engine=engine):
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked_text(self.flat_scope(count), engine)
                    self.assert_cause(caught.exception, dict(code='S_LIMIT', line=line, column=column))
                    self.assertEqual(caught.exception.message,
                                     'failure-scope expansion exceeds 8192 syntax nodes')

    def test_flat_scope_reports_ordinary_name_error_before_expansion(self):
        source = self.flat_scope(984)
        self.assertEqual(source.count('return Ok(v);'), 2)
        source = source.replace('return Ok(v);', 'return Ok(missing_payload);', 1)
        for engine in ENGINES:
            with self.subTest(engine=engine):
                with self.assertRaises(Diagnostic) as caught:
                    self.checked_text(source, engine)
                self.assert_cause(caught.exception, dict(code='S_NAME', token_text='missing_payload'))


if __name__ == '__main__':
    unittest.main()
