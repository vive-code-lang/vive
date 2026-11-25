"""Literal accounting answers, not language performance or model measurements."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

accounting = import_module('surface.authoring.acceptance.accounting')
ENCODINGS = ['cl100k_base@tiktoken-0.12.0', 'o200k_base@tiktoken-0.12.0']


def fixture():
    tasks = [dict(id=f'{family}-{i}', revision='2'*40, family=family, mode='generation' if i < 2 else 'repair')
             for family in ('scalar', 'collections', 'resources', 'concurrency', 'foreign', 'maintenance')
             for i in range(4)]
    registration = dict(schema_version=1, tasks=tasks, models=['synthetic-A', 'synthetic-B'],
                        revision='1'*40, grader_revision='3'*40,
                        treatment_revisions=dict(surface='4'*40, core='5'*40),
                        repetitions=1, source_tokenizers=ENCODINGS,
                        source_scope='complete-authored-closure', minimum_accepted_per_treatment=23)
    records = []
    for model in registration['models']:
        for task in tasks:
            for language in ('surface', 'core'):
                factor = 1 if language == 'surface' else 2
                records.append(dict(model=model, repetition=0, task=task['id'], language=language,
                    registration_revision='1'*40, task_revision='2'*40, grader_revision='3'*40,
                    treatment_revision=registration['treatment_revisions'][language],
                    finished=True, attempts=[dict(status='submitted', accepted=True,
                        usage=dict(input=3*factor, cache_create=2*factor, cache_read=factor, output=4*factor))],
                    source_tokens={name:5*factor for name in ENCODINGS}))
    return registration, records


class AcceptanceAccounting(unittest.TestCase):
    def report(self, records=None, registration=None):
        default_registration, default_records = fixture()
        return accounting.evaluate(default_registration if registration is None else registration,
                                   default_records if records is None else records)

    def test_known_half_ratio_counts_cached_input_once_and_never_certifies_language(self):
        report = self.report()
        self.assertTrue(report['conditional_sample_gate'])
        self.assertFalse(report['language_acceptance_established'])
        for model in report['models']:
            surface, core = (model['treatments'][k] for k in ('surface', 'core'))
            self.assertEqual((surface['known_provider_tokens'], core['known_provider_tokens']), (240, 480))
            self.assertEqual((surface['accepted'], core['accepted']), (24, 24))
            self.assertEqual((surface['provider_tokens_per_accepted'], core['provider_tokens_per_accepted']), (10, 20))
            self.assertEqual(model['matched_source_medians'], {name:0.5 for name in ENCODINGS})
            self.assertEqual((model['matched_provider_median'], model['failure_inclusive_ratio']), (0.5, 0.5))

    def test_surface_failure_stays_charged_and_cannot_hide_in_successful_pairs(self):
        registration, rows = fixture(); rows[0]['attempts'][0]['accepted'] = False
        report = self.report(rows, registration); model = report['models'][0]
        self.assertEqual(model['matched_provider_median'], 0.5)
        self.assertAlmostEqual(model['failure_inclusive_ratio'], 0.5217391304347826)
        self.assertEqual(model['treatments']['surface']['known_provider_tokens'], 240)
        self.assertEqual(model['treatments']['surface']['accepted'], 23)
        self.assertFalse(model['conditions']['no_core_only_successes'])
        self.assertFalse(report['conditional_sample_gate'])

    def test_surface_can_succeed_where_core_failed_without_losing_core_attempt_cost(self):
        registration, rows = fixture(); rows[1]['attempts'][0]['accepted'] = False
        model = self.report(rows, registration)['models'][0]
        self.assertEqual(model['treatments']['core']['known_provider_tokens'], 480)
        self.assertAlmostEqual(model['failure_inclusive_ratio'], 0.4791666666666667)
        self.assertTrue(model['conditional_sample_gate'])

    def test_failed_repair_attempt_and_provider_error_still_count(self):
        for status in ('submitted', 'timeout', 'provider-error'):
            registration, rows = fixture(); attempt = deepcopy(rows[0]['attempts'][0])
            attempt.update(status=status, accepted=False); rows[0]['attempts'].insert(0, attempt)
            with self.subTest(status=status):
                model = self.report(rows, registration)['models'][0]
                self.assertEqual(model['treatments']['surface']['known_provider_tokens'], 250)
                self.assertEqual(model['treatments']['surface']['attempts'], 25)
                self.assertAlmostEqual(model['failure_inclusive_ratio'], 0.5208333333333334)
                self.assertFalse(model['conditional_sample_gate'])
                if status != 'submitted':
                    self.assertEqual(model['treatments']['surface']['records'][0]['attempts'][0]['status'], status)

    def test_zero_accepted_is_undefined_cost_and_a_failed_condition(self):
        registration, rows = fixture()
        for row in rows:
            if row['language'] == 'surface': row['attempts'][0]['accepted'] = False
        report = self.report(rows, registration)
        for model in report['models']:
            self.assertEqual(model['treatments']['surface']['known_provider_tokens'], 240)
            self.assertIsNone(model['treatments']['surface']['provider_tokens_per_accepted'])
            self.assertIsNone(model['failure_inclusive_ratio'])
        self.assertFalse(report['conditional_sample_gate'])

    def test_unknown_usage_or_interruption_is_a_lower_bound_never_free(self):
        for defect in ('unknown', 'unfinished', 'unstarted'):
            registration, rows = fixture()
            if defect == 'unknown': rows[0]['attempts'][0]['usage']['input'] = None
            elif defect == 'unfinished': rows[0]['finished'] = False
            else: rows[0].update(finished=False, attempts=[])
            model = self.report(rows, registration)['models'][0]
            with self.subTest(defect=defect):
                self.assertFalse(model['conditions']['complete_accounting'])
                self.assertIsNone(model['failure_inclusive_ratio'])
                self.assertFalse(model['conditional_sample_gate'])
                if defect == 'unknown':
                    self.assertEqual(model['treatments']['surface']['known_provider_tokens'], 237)

    def test_one_model_regression_cannot_be_pooled_away(self):
        registration, rows = fixture()
        for row in rows:
            if row['model'] == 'synthetic-B' and row['language'] == 'surface':
                row['attempts'][0]['usage']['output'] = 6
        report = self.report(rows, registration)
        self.assertTrue(report['models'][0]['conditional_sample_gate'])
        self.assertEqual(report['models'][1]['failure_inclusive_ratio'], 0.6)
        self.assertFalse(report['conditional_sample_gate'])

    def test_missing_duplicate_or_unregistered_rows_refuse(self):
        for defect in ('missing', 'duplicate', 'model', 'language', 'repetition',
                       'negative', 'bool-usage', 'usage-list'):
            registration, rows = fixture()
            if defect == 'missing': rows.pop()
            elif defect == 'duplicate': rows[1] = deepcopy(rows[0])
            elif defect == 'model': rows[0]['model'] = 'unregistered'
            elif defect == 'language': rows[0]['language'] = 'generated-core'
            elif defect == 'repetition': rows[0]['repetition'] = registration['repetitions']
            elif defect == 'negative': rows[0]['attempts'][0]['usage']['input'] = -1
            elif defect == 'bool-usage': rows[0]['attempts'][0]['usage']['input'] = True
            else: rows[0]['attempts'][0]['usage'] = ['input', 'cache_create', 'cache_read', 'output']
            with self.subTest(defect=defect), self.assertRaises(ValueError):
                self.report(rows, registration)

    def test_same_task_id_with_stale_registration_or_grader_refuses(self):
        for field in ('registration_revision', 'task_revision', 'grader_revision', 'treatment_revision'):
            registration, rows = fixture(); rows[0][field] = 'f'*40
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.report(rows, registration)
        with self.assertRaises(ValueError):
            self.report([])

    def test_family_and_repair_costs_stay_visible(self):
        model = self.report()['models'][0]
        self.assertEqual(model['families']['scalar']['accepted_pairs'], 4)
        self.assertEqual(model['families']['scalar']['treatments']['surface']['known_provider_tokens'], 40)
        self.assertEqual(model['modes']['repair']['accepted_pairs'], 12)
        self.assertEqual(model['modes']['repair']['treatments']['core']['known_provider_tokens'], 240)

    def test_aggregate_conditions_do_not_claim_each_family_or_repair_mode_wins(self):
        registration, rows = fixture()
        for row in rows:
            if row['language'] == 'surface':
                amount = 30 if row['task'].startswith('scalar-') else 2
                row['attempts'][0]['usage'] = dict(input=amount, cache_create=0, cache_read=0, output=0)
        model = self.report(rows, registration)['models'][0]
        self.assertTrue(model['conditional_sample_gate'])
        self.assertAlmostEqual(model['failure_inclusive_ratio'], 1/3)
        self.assertEqual(model['families']['scalar']['failure_inclusive_ratio'], 1.5)
        registration, rows = fixture(); registration['minimum_accepted_per_treatment'] = 12
        repair_ids = {t['id'] for t in registration['tasks'] if t['mode'] == 'repair'}
        for row in rows:
            if row['task'] in repair_ids: row['attempts'][0]['accepted'] = False
        model = self.report(rows, registration)['models'][0]
        self.assertTrue(model['conditional_sample_gate'])
        self.assertIsNone(model['modes']['repair']['failure_inclusive_ratio'])

    def test_malformed_container_shapes_refuse_as_evidence_errors(self):
        for field, value in (('schema_version', True), ('models', 'AB'),
                             ('source_tokenizers', 'XY'), ('tasks', {})):
            registration, rows = fixture(); registration[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.report(rows, registration)

    def test_display_rounding_cannot_change_exact_gate_or_erase_large_ratios(self):
        registration, rows = fixture()
        for row in rows:
            row['attempts'][0]['usage'] = dict(input=(2**100+1 if row['language']=='surface' else 2**101),
                                               cache_create=0, cache_read=0, output=0)
        report = self.report(rows, registration)
        self.assertEqual(report['models'][0]['failure_inclusive_ratio'], 0.5)
        self.assertFalse(report['conditional_sample_gate'])
        ratio = report['exact_rationals']['/models/0/failure_inclusive_ratio']
        self.assertEqual(ratio, dict(numerator=2**100+1, denominator=2**101))
        for row in rows:
            if row['language']=='surface': row['attempts'][0]['usage']['input'] = 10**400
        report = self.report(rows, registration)
        self.assertIsNone(report['models'][0]['failure_inclusive_ratio'])
        self.assertFalse(report['conditional_sample_gate'])
        self.assertIn('/models/0/failure_inclusive_ratio', report['exact_rationals'])

    def test_cli_writes_new_report_and_preserves_inputs_and_existing_outputs(self):
        registration, rows = fixture()
        with TemporaryDirectory() as directory:
            source, output = Path(directory)/'cohort.json', Path(directory)/'account.json'
            original = json.dumps(dict(registration=registration, records=rows))
            source.write_text(original)
            cmd = [sys.executable, accounting.__file__, str(source), '--output', str(output)]
            run = subprocess.run(cmd, capture_output=True, text=True, timeout=10)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(source.read_text(), original)
            self.assertTrue(json.loads(output.read_text())['conditional_sample_gate'])
            before = output.read_bytes()
            self.assertEqual(subprocess.run(cmd, capture_output=True, timeout=10).returncode, 2)
            self.assertEqual(output.read_bytes(), before)
            output.unlink(); source.write_text(json.dumps(dict(registration=registration, records=[])))
            self.assertEqual(subprocess.run(cmd, capture_output=True, timeout=10).returncode, 2)
            self.assertEqual(json.loads(output.read_text())['status'], 'invalid-evidence')

    def test_cli_rejects_short_tape_for_very_large_plan(self):
        registration, rows = fixture()
        registration['repetitions'] = 1 << 80
        with TemporaryDirectory() as directory:
            source, output = Path(directory)/'cohort.json', Path(directory)/'account.json'
            source.write_text(json.dumps(dict(registration=registration, records=rows)))
            cmd = [sys.executable, accounting.__file__, str(source), '--output', str(output)]
            run = subprocess.run(cmd, capture_output=True, text=True, timeout=10)
            self.assertEqual(run.returncode, 2, run.stderr)
            report = json.loads(output.read_text())
            self.assertEqual(report['status'], 'invalid-evidence')
            self.assertFalse(report['conditional_sample_gate'])

    def test_cli_rejects_ambiguous_evidence_before_accounting(self):
        registration, rows = fixture()
        tape = json.dumps(dict(registration=registration, records=rows))
        duplicate_usage = tape.replace('"input": 3,', '"input": 300, "input": 3,', 1)
        duplicate_plan = tape.replace('"repetitions": 1,', '"repetitions": 2, "repetitions": 1,', 1)
        with TemporaryDirectory() as directory:
            root = Path(directory)
            for mode, raw in (('accounting-only', duplicate_usage), ('registration-structure', duplicate_plan)):
                with self.subTest(mode=mode):
                    source, output = root/f'{mode}.json', root/f'{mode}-report.json'
                    source.write_text(raw)
                    cmd = [sys.executable, accounting.__file__, str(source), '--output', str(output)]
                    if mode == 'registration-structure':
                        cmd.append('--registration-only')
                    run = subprocess.run(cmd, capture_output=True, text=True, timeout=10)
                    self.assertEqual(run.returncode, 2, run.stderr)
                    report = json.loads(output.read_text())
                    self.assertEqual((report['scope'], report['status']), (mode, 'invalid-evidence'))
                    self.assertFalse(report['conditional_sample_gate'])

    def test_registration_only_checks_structure_and_counts_before_any_attempts(self):
        registration, _ = fixture()
        registration['repetitions'] = 3
        with TemporaryDirectory() as directory:
            root = Path(directory)
            source = root/'registration.json'
            source.write_text(json.dumps(dict(registration=registration)))
            valid, invalid = root/'valid.json', root/'invalid.json'
            command = [sys.executable, accounting.__file__, str(source), '--registration-only', '--output']
            result = subprocess.run([*command, valid], capture_output=True, text=True, timeout=10)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(valid.read_text()), {
                'scope': 'registration-structure', 'status': 'valid',
                'tasks_by_family': {'scalar': 4, 'collections': 4, 'resources': 4,
                                    'concurrency': 4, 'foreign': 4, 'maintenance': 4},
                'model_configurations': 2, 'repetitions': 3, 'planned_records': 288,
                'language_acceptance_established': False,
            })
            registration['tasks'].pop()
            source.write_text(json.dumps(dict(registration=registration)))
            result = subprocess.run([*command, invalid], capture_output=True, text=True, timeout=10)
            self.assertEqual(result.returncode, 2, result.stderr)
            report = json.loads(invalid.read_text())
            self.assertEqual((report['scope'], report['status']), ('registration-structure', 'invalid-evidence'))
            self.assertIn('24 unique tasks', report['error'])

    def test_post_acceptance_attempt_is_retained_and_flags_protocol(self):
        registration, rows = fixture(); rows[0]['attempts'].append(deepcopy(rows[0]['attempts'][0]))
        model = self.report(rows, registration)['models'][0]
        self.assertEqual(model['treatments']['surface']['known_provider_tokens'], 250)
        self.assertTrue(model['treatments']['surface']['protocol_violations'])
        self.assertFalse(model['conditional_sample_gate'])

    def test_success_floor_scope_and_family_omissions_do_not_silently_relax(self):
        for defect in ('floor', 'scope', 'family', 'model', 'repetition'):
            registration, rows = fixture()
            if defect == 'floor': registration['minimum_accepted_per_treatment'] = 0
            elif defect == 'scope': registration['source_scope'] = 'fragment-only'
            elif defect == 'family': registration['tasks'][-1]['family'] = 'scalar'
            elif defect == 'model': registration['models'] = ['synthetic-A']
            else: registration['repetitions'] = True
            # Remove the whole family for this malformed registration control.
            if defect == 'family':
                for task in registration['tasks']:
                    if task['family'] == 'maintenance': task['family'] = 'scalar'
            with self.subTest(defect=defect), self.assertRaises(ValueError):
                self.report(rows, registration)
