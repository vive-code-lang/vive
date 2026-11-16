"""Source-only checks of the independently frozen same-function contract.

The base, budgets and additions are frozen independent oracles.
The retained Reader declaration capture is not fresh provider/Core admission.
Runtime histories and R07's provider binding have separate replay fixtures.
"""
from copy import deepcopy
import gzip
import subprocess
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load, parse, request
from surface.tests.component.pattern_scope_support import binding_names, token_at, syntax_node_count

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/pattern-in-scope'
OLD = ROOT / 'surface/tests/pattern-scope-composition'
ENGINES = ('file', 'control')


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

    def library(self):
        return Provider(HERE / 'provider.vive', deepcopy(self.reader))

    def checked(self, relative, engine='file'):
        path = HERE / relative
        if engine == 'file':
            return load(path, self.library())
        return load(path, self.library(), source=path.read_text(), source_profile='control')

    def checked_text(self, source, engine):
        if engine == 'control':
            return check(source, self.library())
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        path = Path(directory.name) / 'candidate.vive'
        path.write_text(source)
        return load(path, self.library())

    def assert_json(self, actual, expected):
        # JSON equality distinguishes bool/int instead of Python's True == 1.
        self.assertEqual(json.dumps(actual, sort_keys=True, separators=(',', ':')),
                         json.dumps(expected, sort_keys=True, separators=(',', ':')))

    def assert_emitters(self, checked, entries):
        for entry in entries:
            for style in ('inline', 'shared'):
                with self.subTest(entry=entry, style=style):
                    text, mapping = export(checked, entry, calls=style)
                    self.assertIsInstance(text, str)
                    self.assertIn('call close_reader ', text)
                    self.assertIsInstance(mapping, list)
                    self.assertTrue(mapping)

    def assert_refusal(self, relative, expected, engine):
        with self.assertRaises(Diagnostic) as caught:
            self.checked(relative, engine)
        diagnostic = caught.exception
        self.assert_cause(diagnostic, expected, (HERE / relative).read_text())

    def assert_cause(self, diagnostic, expected, source):
        self.assertEqual(diagnostic.code, expected['code'])
        for field, attribute in (('line', 'line'), ('column', 'column')):
            if field in expected:
                self.assertEqual(getattr(diagnostic.token, attribute), expected[field])
        if 'token_text' in expected:
            self.assertEqual(token_at(source, diagnostic), expected['token_text'])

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
                self.assert_emitters(ordinary, ('run',))
                with self.assertRaises(Diagnostic) as caught:
                    self.checked_text(source, engine)
                self.assert_cause(caught.exception, dict(code='S_SCOPE', token_text='Got', line=15, column=3), source)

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
            self.assert_cause(caught.exception, dict(code='S_SCOPE', token_text='Ok', line=13, column=3), worker)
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
            self.assertIn('helpers.guard', checked.functions['run']['calls'])
            self.assertEqual(set(checked.functions['helpers.guard']['calls']), {'helpers.choose'})
            self.assertIn('value', binding_names(checked, 'helpers', 'guard'))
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
                core, _ = export(ordinary, 'run')
                for target in ('open_reader', 'read_reader', 'close_reader'):
                    self.assertIn(f'call {target} ', core)
                self.assert_emitters(ordinary, ('run', 'fallback_trap'))
                with self.assertRaises(Diagnostic) as caught:
                    self.checked_text(sources['pattern'], engine)
                self.assert_cause(caught.exception,
                                  dict(code='S_SCOPE', token_text='open_reader', line=12, column=19), sources['pattern'])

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
                self.assert_emitters(ordinary, ('run',))
                with self.assertRaises(Diagnostic) as caught:
                    self.checked_text(source, engine)
                self.assert_cause(caught.exception,
                                  dict(code='S_SCOPE', token_text='close_reader', line=10, column=12), source)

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
                original = subprocess.check_output(['git', 'cat-file', 'blob', row['blob']], cwd=ROOT)
                self.assertEqual((HERE / row['path']).read_bytes(), original)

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
                self.assertIn('v', binding_names(checked, None, 'bad_same'))
                self.assert_emitters(checked, ('via_plain', 'via_read'))

    def test_retained_edit_owner_is_validated_in_unused_function(self):
        source = (HERE / 'refusals/R05-retained-owner-loss.vive').read_text()
        consumed = '    closed := close_reader(h);'
        self.assertEqual(source.count(consumed), 1)
        for engine in ENGINES:
            with self.subTest(engine=engine):
                self.checked_text(source.replace(consumed, '    observed := read_reader(h);'), engine)
                with self.assertRaises(Diagnostic) as caught:
                    self.checked_text(source, engine)
                self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_exact_8192_final_budget_admits_pattern_and_explicit_match(self):
        accepted = [row for row in self.budgets['cases'] if row['expected']['admission'] == 'checked']
        self.assertEqual(len(accepted), 4)
        for row in accepted:
            for engine in ENGINES:
                with self.subTest(case=row['id'], engine=engine):
                    self.assertEqual(len((HERE / row['source']).read_bytes()), row['count']['ASCII_bytes'])
                    checked = self.checked(row['source'], engine)
                    self.assertEqual(len(checked.functions), row['expected']['functions'])
                    self.assertEqual(checked.observation['failure_scope_report']['scope_cost'],
                                     row['expected']['final_expanded_nodes'])
                    tokens = request('lex', path=str(HERE / row['source']))
                    self.assertEqual(len(tokens) - 1, row['count']['lexer_without_eof'])

    def test_first_over_budget_is_final_8193_not_a_parser_or_raw_snapshot_limit(self):
        for row in self.budgets['cases']:
            if row['expected']['admission'] != 'refused':
                continue
            path = HERE / row['source']
            # The parser and lexer admit the complete text before scope checking.
            tokens = request('lex', path=str(path))
            self.assertEqual(len(tokens) - 1, row['count']['lexer_without_eof'])
            self.assertTrue(parse(path.read_text())['declarations'])
            for engine in ENGINES:
                with self.subTest(case=row['id'], engine=engine):
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(row['source'], engine)
                    self.assertEqual(caught.exception.code, row['expected']['code'])
                    self.assertIn('failure-scope expansion', caught.exception.message)

    def test_old_raw_and_normalized_budget_controls_select_distinct_causes(self):
        for directory, cause in (('raw-over', 'pattern snapshots'),
                                 ('normalized-over', 'failure-scope expansion')):
            path = OLD / 'sources/budgets' / directory / 'entry.vive'
            with self.subTest(directory=directory):
                with self.assertRaises(Diagnostic) as caught:
                    load(path, self.library())
                self.assertEqual(caught.exception.code, 'S_LIMIT')
                self.assertIn(cause, caught.exception.message)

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
                self.assertEqual(len(request('lex', path='candidate.vive', source=source)) - 1, tokens)
                self.assertEqual(syntax_node_count(parse(source)), raw_nodes)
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
                self.assertEqual(checked.observation['failure_scope_report']['scope_cost'], 8184)
                self.assert_json(checked.api(), self.api['full'])
                for style in ('inline', 'shared'):
                    with self.assertRaises(Diagnostic) as caught:
                        export(checked, 'run', calls=style)
                    self.assertEqual(caught.exception.code, 'S_LIMIT')
                    self.assertIn('slot budget', caught.exception.message)

    def test_flat_scope_preserves_existing_first_overflow_span(self):
        for count, line, column in ((626, 646, 24), (900, 284, 3)):
            for engine in ENGINES:
                with self.subTest(count=count, engine=engine):
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked_text(self.flat_scope(count), engine)
                    self.assert_cause(caught.exception, dict(code='S_LIMIT', line=line, column=column), self.flat_scope(count))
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
                self.assert_cause(caught.exception, dict(code='S_NAME', token_text='missing_payload'), source)


if __name__ == '__main__':
    unittest.main()
