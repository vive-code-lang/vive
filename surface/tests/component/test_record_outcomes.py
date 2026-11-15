"""Independent private copyable record-outcome checks; execution unrun by author.

Original Sources and independent values precede implementation; informed controls stay separate.
"""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/records/outcomes'
INFORMED = PACKET / 'informed'


def fixture(row, cases):
    recipe = row
    if 'positive' in row:
        row = next(item for item in cases['accepted'] if item['id'] == row['positive'])
    files = {name: (PACKET / source).read_text() for name, source in row['files'].items()}
    if 'file' in recipe:
        for old, new in recipe.get('replace_once', []):
            if files[recipe['file']].count(old) != 1:
                raise ValueError('literal replacement must match once: ' + repr(old))
            files[recipe['file']] = files[recipe['file']].replace(old, new)
        files[recipe['file']] += recipe.get('append', '')
    return files


def scalar_api(named=False):
    value = {'profile': 'scalar-0', 'module': 'record_named' if named else 'record_result',
             'domains': {'Wide': [0, 63]},
             'functions': {'run': {'parameters': [['n', 'Wide'], ['flag', 'Bool']], 'result': 'Wide'}}}
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class RecordOutcomes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())

    def setUp(self):
        for name in ('Popen', 'run', 'check_output'):
            guard = patch.object(subprocess, name, side_effect=AssertionError('Source-only test launched a process'))
            guard.start()
            self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                (root / name).write_text(text)
            yield load(root / 'source.vive')

    def case(self, identity):
        return next(row for row in self.cases['accepted'] if row['id'] == identity)

    def test_original_literal_recipes_manual_values_and_input_pair_are_frozen(self):
        self.assertEqual(len(self.cases['accepted']), 3)
        self.assertEqual(len(self.cases['refused']), 10)
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors']],
                         [8, 0, 0, None, 8, 0, 0, None, 8, 0, 0, 1, None])
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertIn('source.vive', fixture(row, self.cases))
        explicit = fixture(self.case('P01-result-explicit'), self.cases)['source.vive']
        inferred = fixture(self.case('P02-result-inferred-input'), self.cases)['source.vive']
        self.assertEqual(inferred, explicit.replace('pass(value:Result[Pair,Code])', 'pass(value)'))
        for row in self.cases['behaviors']:
            if row['expected']['status'] == 'trap':
                self.assertEqual(row['expected']['physical_output'], 987654321)
            if 'reused_value_from' in row:
                path, identity = row['reused_value_from'].split('#')
                prior = json.loads((ROOT / path).read_text())['behaviors']
                old = next(item for item in prior if item['id'] == identity)
                self.assertEqual(row['inputs'], old['inputs'])
                self.assertEqual(row['expected'], old['expected'])

    def test_private_record_outcomes_preserve_selected_scalar_host_contract(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                self.assertEqual(checked.api('run'), scalar_api(named=row['id'] == 'P03-named-record-payload'))
                self.assertNotIn('records', checked.api('run'))
                self.assertNotIn('sums', checked.api('run'))
                self.assertEqual(set(checked.resources), set())
                default = checked.api()
                self.assertEqual(set(default['functions']), {'run'})
                self.assertNotIn('Reply', default.get('sums', {}))
                self.assertIsInstance(json.dumps(default), str)
                for emit in (lambda: Emitter(checked).program_export('forward'), lambda: emit_shared(checked, 'forward')):
                    with self.assertRaises(Diagnostic) as caught:
                        emit()
                    self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_both_emitters_keep_valid_standalone_source_correspondence(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                for strategy in ('inline', 'shared'):
                    with self.subTest(strategy=strategy):
                        core, mapping = (Emitter(checked).program_export('run') if strategy == 'inline'
                                         else emit_shared(checked, 'run'))
                        self.assertTrue(core)
                        self.assertTrue(mapping)
                        for position in mapping:
                            self.assertIs(type(position['core_line']), int)
                            self.assertGreaterEqual(position['core_line'], 1)
                            self.assertLessEqual(position['core_line'], len(core.splitlines()))
                            self.assertGreaterEqual(position['line'], 1)
                            self.assertGreaterEqual(position['column'], 1)
                            self.assertIsNone(position.get('source'))

    def test_exact_private_input_inference_matches_explicit_contract_and_emission(self):
        with self.checked(fixture(self.case('P01-result-explicit'), self.cases)) as explicit:
            with self.checked(fixture(self.case('P02-result-inferred-input'), self.cases)) as inferred:
                self.assertEqual(str(explicit.functions['pass'].parameter_types[0].root().name), 'Result[Pair,Code]')
                self.assertEqual(str(inferred.functions['pass'].parameter_types[0].root().name), 'Result[Pair,Code]')
                self.assertEqual(explicit.api('run'), inferred.api('run'))
                left, right = context.describe(explicit, 'pass'), context.describe(inferred, 'pass')
                for key in ('records', 'domains'):
                    self.assertEqual(left[key], right[key])
                self.assertEqual(left['functions']['pass']['parameters'], right['functions']['pass']['parameters'])
                for strategy in ('inline', 'shared'):
                    def emit(checked):
                        return (Emitter(checked).program_export('run') if strategy == 'inline'
                                else emit_shared(checked, 'run'))
                    a, a_map = emit(explicit)
                    b, b_map = emit(inferred)
                    self.assertEqual(a, b)
                    normalized = lambda rows: [(item['core_line'], item.get('source')) for item in rows]
                    self.assertEqual(normalized(a_map), normalized(b_map))

    def test_context_closes_outcome_record_and_numeric_contracts(self):
        for identity, key in (('P01-result-explicit', 'result_pass'), ('P03-named-record-payload', 'named_pass')):
            with self.subTest(case=identity), self.checked(fixture(self.case(identity), self.cases)) as checked:
                view = context.describe(checked, 'pass')
                expected = self.cases['context'][key]
                self.assertEqual(view['functions']['pass']['parameters'], expected['parameters'])
                self.assertEqual(view['functions']['pass']['result'], expected['result'])
                self.assertEqual(view['records'], expected['records'])
                self.assertEqual(view['domains'], expected['domains'])
                if 'sums' in expected:
                    self.assertEqual(view['sums'], expected['sums'])
                self.assertIsInstance(json.dumps(view), str)
                expanded = context.describe(checked, 'run', dependencies=True)
                self.assertEqual(expanded['records'], expected['records'])
                self.assertEqual(expanded['domains'], {'Wide': [0, 63], 'Count': [0, 17], 'Code': [0, 0]})
                self.assertIsInstance(json.dumps(expanded), str)

    def test_nominal_error_and_explicit_profile_exclusions_refuse(self):
        for row in self.cases['refused']:
            if row['id'] in {'N03-public-record-outcome-helper', 'N04-public-record-outcome-declaration'}:
                # S-OUTCOME-009 explicitly adopts these closed Source contracts;
                # preserve their original private-only exclusion predictions.
                self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
                with self.subTest(adopted=row['id']), self.checked(fixture(row, self.cases)) as checked:
                    if row['id'] == 'N03-public-record-outcome-helper':
                        # #425 admits this closed scalar-input producer; old CASES is historical.
                        function = checked.api('make')['functions']['make']
                        self.assertNotIn('surface_only', function)
                        self.assertEqual(function['native_words']['result_words'], 3)
                    else:
                        self.assertTrue(any(name.endswith('Reply') for name in checked.api()['sums']))
                continue
            if row['id'] == 'N08-mixed-record-scalar-arm':
                # S-OUTCOME-010 adopts private mixed fields; old CASES stays frozen.
                self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
                with self.subTest(adopted=row['id']), self.checked(fixture(row, self.cases)) as checked:
                    kind = next(kind for name, kind in checked.sums.items() if name.rsplit('.', 1)[-1] == 'Bad')
                    self.assertEqual(len(kind.payloads('Both')), 2)
                    self.assertEqual(kind.width, 4)
                    self.assertFalse(any(name.endswith('Bad') for name in checked.api().get('sums', {})))
                continue
            if row['id'] == 'N07-record-error-excluded':
                # S-OUTCOME-012 explicitly adopts this copyable error contract.
                self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
                with self.checked(fixture(row, self.cases)) as declared:
                    result = declared.functions['bad'].result
                    self.assertIn(result.err, declared.records)
                    self.assertEqual(result.width, 3)
                continue
            if row['id'] == 'N06-record-payload-scalar-pattern':
                # S-OUTCOME-013 adopts exact copyable record payload patterns.
                self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
                with self.checked(fixture(row, self.cases)) as declared:
                    Emitter(declared).program_export('run')
                    emit_shared(declared, 'run')
                continue
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(fixture(row, self.cases)):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            self.assertGreaterEqual(caught.exception.token.line, 1)
            self.assertGreaterEqual(caught.exception.token.column, 1)

    def test_legacy_scalar_result_and_named_outcome_native_entries_stay_admitted(self):
        source = '''module legacy;
        pub domain N=0..3; pub domain E=0..0;
        pub sum Scalar { Have(N), Empty }
        pub result(n:N)->Result[N,E]{if n==0{return Err(0);}return Ok(n);}
        pub named(n:N,flag:Bool)->Scalar{if flag{return Have(n);}return Empty();}'''
        with self.checked({'source.vive': source}) as checked:
            result = checked.api('result')['functions']['result']
            self.assertEqual(set(result['result']), {'Result'})
            self.assertEqual(result['result']['Result'][0], result['parameters'][0][1])
            for name in ('result', 'named'):
                self.assertFalse(checked.api(name)['functions'][name].get('surface_only', False))
                Emitter(checked).program_export(name)
                emit_shared(checked, name)
        # Actual old native tag/padding/ABI receipts remain separate controls.

    def test_informed_nested_record_success_payload_has_no_two_word_assumption(self):
        source = (INFORMED / 'nested-payload.vive').read_text()
        with self.checked({'source.vive': source}) as checked:
            self.assertEqual(checked.api('run'), scalar_api())
            view = context.describe(checked, 'pass')
            self.assertEqual(view['functions']['pass']['parameters'], [['value', 'Result[Bundle,Code]']])
            self.assertEqual(view['functions']['pass']['result'], 'Result[Bundle,Code]')
            self.assertEqual(view['records'], {
                'Pair': [['left', 'Count'], ['ready', 'Bool']],
                'Bundle': [['item', 'Pair'], ['bonus', 'Count']]})
            self.assertEqual(view['domains'], {'Count': [0, 17], 'Code': [0, 0]})
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')
        informed = json.loads((INFORMED / 'CASES.json').read_text())
        self.assertEqual(informed['behaviors'][0]['expected'], {'status': 'returned', 'value': 8, 'physical_output': 8})


    def test_informed_status_offsets_keep_scalar_api_and_outcome_schema(self):
        for name, named, key in (('result-status.vive', False, 'result_pass'),
                                 ('named-status.vive', True, 'named_pass')):
            text = (INFORMED / name).read_text()
            with self.subTest(source=name), self.checked({'source.vive': text}) as checked:
                self.assertEqual(checked.api('run'), scalar_api(named=named))
                default = checked.api()
                self.assertEqual(set(default['functions']), {'run'})
                self.assertNotIn('Reply', default.get('sums', {}))
                self.assertIsInstance(json.dumps(default), str)
                view = context.describe(checked, 'pass')
                expected = self.cases['context'][key]
                self.assertEqual(view['functions']['pass']['parameters'], expected['parameters'])
                self.assertEqual(view['functions']['pass']['result'], expected['result'])
                self.assertEqual(view['records'], expected['records'])
                self.assertEqual(view['domains'], expected['domains'])
                if 'sums' in expected:
                    self.assertEqual(view['sums'], expected['sums'])
                Emitter(checked).program_export('run')
                emit_shared(checked, 'run')
        informed = json.loads((INFORMED / 'CASES.json').read_text())
        result = [r['expected']['value'] for r in informed['behaviors']
                  if r['accepted'] == 'A02-result-status-sensitive']
        named = [r['expected']['value'] for r in informed['behaviors']
                 if r['accepted'] == 'A03-named-status-sensitive']
        self.assertEqual(result, [2, 2, 8, None])
        self.assertEqual(named, [16, 9, 26, None, 2, 6, 3, 3])
        # These scalar observers distinguish selected branches; they cannot
        # directly inspect private inactive padding or prove native correctness.



    def test_informed_typed_local_resolves_private_record_outcome_input(self):
        source = (INFORMED / 'typed-local-input.vive').read_text()
        with self.checked({'source.vive': source}) as checked:
            self.assertEqual(str(checked.functions['project'].parameter_types[0].root().name),
                             'Result[Pair,Code]')
            self.assertEqual(str(checked.functions['pass'].parameter_types[0].root().name),
                             'Result[Pair,Code]')
            self.assertEqual(checked.api('run'), scalar_api())
            view = context.describe(checked, 'project')
            self.assertEqual(view['functions']['project']['parameters'], [['value', 'Result[Pair,Code]']])
            self.assertEqual(view['functions']['project']['result'], 'Result[Wide,Code]')
            self.assertEqual(view['records'], {'Pair': [['left', 'Count'], ['ready', 'Bool']]})
            self.assertEqual(view['domains'], {'Wide': [0, 63], 'Count': [0, 17], 'Code': [0, 0]})
            self.assertIsInstance(json.dumps(view), str)
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')
        informed = json.loads((INFORMED / 'CASES.json').read_text())
        self.assertEqual([row['expected']['value'] for row in informed['behaviors']
                          if row['accepted'] == 'A04-typed-local-input'], [8, 0, None])



    def test_reviewed_informed_assignment_refuses_before_entry_inference(self):
        baseline = fixture(self.case('P01-result-explicit'), self.cases)
        altered = dict(baseline)
        altered['source.vive'] += (
            '\nassignment_only(value)->Wide { value = make(0,true); return 0; }\n')
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(altered):
                pass
        # Post-review adoption: the established Result assignment guard rejects
        # the unknown target earlier; it does not learn a new entry contract.
        self.assertEqual(caught.exception.code, 'S_TYPE')
        self.assertEqual(caught.exception.message, 'cannot assign a Result to a scalar binding')
        # The existing inferred pass has real call/return anchors, so its
        # parameter reassignment and saved outcome snapshot remain valid.
        with self.checked(fixture(self.case('P02-result-inferred-input'), self.cases)) as checked:
            self.assertEqual(str(checked.functions['pass'].parameter_types[0].root().name),
                             'Result[Pair,Code]')
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')



if __name__ == '__main__':
    unittest.main()
