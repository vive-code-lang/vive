"""Synthetic count arithmetic and gate ordering; no real tokenizer is loaded."""
from copy import deepcopy
from contextlib import ExitStack
import gzip
from functools import partial
from importlib import import_module
import io
import json
from pathlib import Path
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import Mock, patch

e = import_module('surface.tests.projection-catalog.accounting.account')


def sample():
    files = {role: role.encode() for role in e.ROLES}
    counts = {role: dict(zip(e.ENCODINGS, pair)) for role, pair in zip(e.ROLES,
              ((10, 12), (15, 16), (30, 32), (100, 110), (200, 210)))}
    return files, counts


class ProjectionAccounting(unittest.TestCase):
    def gate_fixture(self, stack, edit=None):
        """Minimal invented receipts test binding mechanics, not compiler validity."""
        binding_pin = 'a' * 40
        plan_path = e.HERE + 'accounting/PLAN.md'
        table = {(e.PLAN_PIN, plan_path): ('9' * 40, b'synthetic plan'),
                 (e.HELPER_PIN, e.HELPER_PATH): ('8' * 40, b'synthetic helper')}
        current = {str(e.ROOT / e.HELPER_PATH): b'synthetic helper'}
        gates, validators, calls = {}, {}, []
        for index, (name, (path, module)) in enumerate(e.MODULES.items()):
            source = str(index + 1) * 40
            blob, archive_blob = str(index + 4) * 40, str(index + 5) * 40
            receipt_path = 'docs/research/results/synthetic/' + name + '.json.gz'
            receipt = dict(status='synthetic', source_revision=source,
                core_tools_built_from='e' * 40, source_objects={path: blob})
            table[source, path] = blob, b'synthetic validator'
            table[binding_pin, receipt_path] = archive_blob, gzip.compress(json.dumps(receipt).encode())
            current[str(e.ROOT / path)] = b'synthetic validator'
            gates[name] = dict(source_revision=source, core_tools_built_from='e' * 40,
                validator=dict(path=path, git_blob=blob), receipt=dict(path=receipt_path, git_blob=archive_blob))
            def validate(value, frozen, label=name):
                calls.append(label)
                if edit == 'validator-failure' and label == 'joint23': raise ValueError('synthetic incomplete native gate')
                return {'synthetic': label}
            validators[module] = SimpleNamespace(validate_report=validate, contracts=lambda: {},
                                                 __file__=str(e.ROOT / path))
        binding = dict(format='projection-accounting-binding-1', gates=gates,
                       plan=dict(revision=e.PLAN_PIN, path=plan_path, git_blob='9' * 40))
        if edit == 'archive': gates['tools2']['receipt']['git_blob'] = 'f' * 40
        elif edit == 'execution': gates['joint23']['core_tools_built_from'] = 'f' * 40
        elif edit == 'validator': gates['runtime13']['validator']['git_blob'] = 'f' * 40
        elif edit == 'current-code': current[str(e.ROOT / e.MODULES['runtime13'][0])] = b'changed validator'
        elif edit == 'missing-gate': del gates['joint23']
        elif edit == 'wrong-plan': binding['plan']['revision'] = 'f' * 40
        elif edit == 'module-origin': validators[e.MODULES['runtime13'][1]].__file__ = '/another/validator.py'
        table[binding_pin, 'binding.json'] = '7' * 40, json.dumps(binding).encode()
        # This fixture supplies live validator modules and worktree bytes.
        stack.enter_context(patch.object(e, 'qualify', partial(e.qualify, archived=False)))
        stack.enter_context(patch.object(e, 'frozen_file', side_effect=lambda rev, path: table[rev, path]))
        stack.enter_context(patch.object(e.shared, 'read_regular', side_effect=lambda path: current[str(path)]))
        def git(*argv):
            if argv[:2] == ('rev-parse', '--verify'):
                return argv[2].removesuffix('^{commit}').encode() + b'\n'
            if argv[0] == 'status': return b''
            raise ValueError('unexpected synthetic Git call')
        stack.enter_context(patch.object(e, 'git', side_effect=git))
        stack.enter_context(patch.object(e, 'import_module', side_effect=lambda name: validators[name]))
        return binding_pin + ':binding.json', calls

    def test_all_three_bound_raw_receipts_validate_before_counting(self):
        with ExitStack() as stack:
            binding, calls = self.gate_fixture(stack)
            result = e.qualify(binding)
        self.assertEqual(calls, ['runtime13', 'tools2', 'joint23'])
        self.assertEqual(list(result['gates']), calls)

    def test_raw_binding_or_validator_failures_never_load_counter(self):
        for edit in ('archive', 'execution', 'validator', 'current-code', 'missing-gate', 'wrong-plan', 'validator-failure', 'module-origin'):
            factory = Mock(side_effect=AssertionError('counter must stay unloaded'))
            with self.subTest(edit=edit), ExitStack() as stack:
                binding, _ = self.gate_fixture(stack, edit)
                with self.assertRaises(ValueError): e.measure(binding, factory)
            factory.assert_not_called()

    def test_root_and_loaded_scopes_charge_setup_symmetrically(self):
        files, counts = sample()
        result = e.analyze(files, counts)
        self.assertEqual(result['totals']['root']['G'], dict(cl100k_base=10, o200k_base=12))
        self.assertEqual(result['totals']['complete_loaded']['G'], dict(cl100k_base=310, o200k_base=332))
        self.assertEqual(result['totals']['complete_loaded']['K'], dict(cl100k_base=330, o200k_base=352))
        self.assertTrue(result['comparisons']['root']['G']['cl100k_base']['meets_local_2x'])
        self.assertFalse(result['comparisons']['complete_loaded']['G']['cl100k_base']['meets_local_2x'])
        self.assertEqual(result['comparisons']['complete_loaded']['G']['cl100k_base']['Surface_over_Core'],
                         dict(numerator=31, denominator=33))
        self.assertEqual(result['comparisons']['complete_loaded']['G']['cl100k_base']['Core_over_Surface'],
                         dict(numerator=33, denominator=31))
        self.assertEqual(result['common_setup_ceiling']['cl100k_base']['Core_over_zero_Surface'],
                         dict(numerator=11, denominator=10))
        self.assertEqual(result['whole_agent_gate'], 'open')
        self.assertEqual(result['observed_reuse'], 'unrun')

    def test_invalid_counts_or_invented_missing_files_refuse(self):
        files, counts = sample()
        for value in (True, False, 0, -1, 1.5, '10', None):
            edited = deepcopy(counts)
            edited['G']['cl100k_base'] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                e.analyze(files, edited)
        for mode in ('missing-role', 'extra-role', 'wrong-encoding'):
            edited = deepcopy(counts)
            if mode == 'missing-role': del edited['H']
            elif mode == 'extra-role': edited['N-identical-policies'] = dict(counts['G'])
            else: edited['G']['another-tokenizer'] = 10
            with self.subTest(mode=mode), self.assertRaises(ValueError): e.analyze(files, edited)

    def test_fraction_direction_and_exact_threshold(self):
        files, counts = sample()
        for role in ('P', 'H'): counts[role] = dict.fromkeys(e.ENCODINGS, 1)
        counts['G'] = dict.fromkeys(e.ENCODINGS, 10)
        counts['K'] = dict.fromkeys(e.ENCODINGS, 22)
        result = e.analyze(files, counts)
        row = result['comparisons']['complete_loaded']['G']['cl100k_base']
        self.assertEqual(row['Surface_over_Core'], dict(numerator=1, denominator=2))
        self.assertEqual(row['Core_over_Surface'], dict(numerator=2, denominator=1))
        self.assertTrue(row['meets_local_2x'])
        counts['K'] = dict.fromkeys(e.ENCODINGS, 21)
        self.assertFalse(e.analyze(files, counts)['comparisons']['complete_loaded']['G']['cl100k_base']['meets_local_2x'])

    def test_returned_scope_metadata_cannot_mutate_next_calculation(self):
        files, counts = sample()
        result = e.analyze(files, counts)
        result['scopes']['complete_loaded']['G'].remove('H')
        again = e.analyze(files, counts)
        self.assertEqual(again['scopes']['complete_loaded']['G'], ['G', 'P', 'H'])

    def test_failed_qualification_never_loads_counter_or_source_files(self):
        factory = Mock(side_effect=AssertionError('counter must not load'))
        with patch.object(e, 'qualify', side_effect=ValueError('incomplete joint replay')), \
                patch.object(e, 'inputs') as inputs, self.assertRaises(ValueError):
            e.measure('binding', factory)
        factory.assert_not_called()
        inputs.assert_not_called()

    def test_counter_is_loaded_only_after_exact_gates_and_frozen_sources(self):
        files, _ = sample()
        calls = []
        def qualify(binding): calls.append(('qualified', binding)); return {'synthetic': True}
        def inputs(): calls.append(('sources',)); return files, {'synthetic': True}
        def factory():
            calls.append(('factory',))
            return lambda encoding, text: len(text)
        with patch.object(e, 'qualify', side_effect=qualify), patch.object(e, 'inputs', side_effect=inputs):
            result = e.measure('frozen-binding', factory)
        self.assertEqual(calls, [('qualified', 'frozen-binding'), ('sources',), ('factory',)])
        self.assertEqual(result['files']['G']['tokens'], dict.fromkeys(e.ENCODINGS, 1))

    def test_actual_five_source_inputs_preserve_explicit_control_and_imports(self):
        files, origins = e.inputs()
        self.assertEqual(tuple(files), e.ROLES)
        self.assertIn(b'core {host_order_count,host_index_count}->CountRead;', files['G'])
        self.assertNotIn(b'core {', files['E'])
        self.assertIn(b'host_order_count(view order:host Order)->CountRead;', files['E'])
        self.assertTrue(files['K'].startswith(b'import ../../host-ordering/algorithm/provider.vive\n'))
        self.assertIn(b'proc host_order_path_length', files['P'])  # Unused setup still counts.
        self.assertIn('selector', origins['E'])
        self.assertTrue(all(origins[role]['utf8_bytes'] == len(files[role]) for role in e.ROLES))

    def test_malformed_or_wrong_binding_refuses_before_tokenizer_import(self):
        with patch.object(e, 'load_counter') as counter:
            for spec in ('', 'main', 'main:path', 'a' * 40 + ':../escape', 'a' * 40 + ':/absolute'):
                with self.subTest(spec=spec), self.assertRaises(ValueError): e.qualify(spec)
        counter.assert_not_called()
        invalid = b'{"format":"projection-accounting-binding-1","gates":{},"plan":{}}'
        with patch.object(e, 'git', return_value=b'a' * 40 + b'\n'), \
                patch.object(e, 'frozen_file', return_value=('b' * 40, invalid)), self.assertRaises(ValueError):
            e.qualify('a' * 40 + ':binding.json')

    def test_tokenizer_contract_refuses_wrong_package_before_import(self):
        with patch.object(e.metadata, 'version', return_value='0.99'), patch.object(e, 'import_module') as load, \
                self.assertRaises(ValueError): e.load_counter()
        load.assert_not_called()

    def test_output_path_must_be_new_owned_ignored_json(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            outside = root / 'outside.json'
            with patch.object(e, 'ROOT', root), patch.object(e, 'measure') as measure, self.assertRaises(ValueError):
                e.main(['--binding', 'unused', '--report', str(outside)])
            measure.assert_not_called()

    def test_shared_helper_parent_initializers_refuse_before_import_or_count(self):
        for parent in ('surface/tests/host-ordering/algorithm/ablation',
                       'surface/tests/host-ordering/algorithm/ablation/accounting'):
            with self.subTest(parent=parent), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                initializer = root / parent / '__init__.py'
                initializer.parent.mkdir(parents=True)
                initializer.write_text('raise AssertionError("must never execute")\n')
                factory = Mock(side_effect=AssertionError('must never load'))
                with patch.object(e, 'ROOT', root), self.assertRaisesRegex(ValueError, 'unreviewed Python initializer'):
                    e.measure('unused', factory)
                factory.assert_not_called()

    def test_failed_cli_keeps_binding_stage_and_error_without_counts(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            source = root / e.HERE / 'accounting/account.py'
            source.parent.mkdir(parents=True)
            source.write_bytes(b'synthetic source\n')
            out = root / '.local/object-model-research/counter-run/report.json'
            def git(*argv):
                if argv == ('rev-parse', 'HEAD'): return b'a' * 40 + b'\n'
                if argv[0] == 'status': return b''
                if argv[0] == 'check-ignore': return argv[1].encode() + b'\n'
                raise ValueError('unexpected synthetic Git')
            def fail(binding, progress):
                progress('qualification')
                raise ValueError('synthetic missing joint receipt')
            with patch.object(e, 'ROOT', root), patch.object(e, 'git', side_effect=git), \
                    patch.object(e, 'frozen_file', return_value=('b' * 40, source.read_bytes())), \
                    patch.object(e, 'measure', side_effect=fail), patch('sys.stderr', io.StringIO()):
                self.assertEqual(e.main(['--binding', 'requested-binding', '--report', str(out)]), 1)
            receipt = json.loads(out.read_text())
            self.assertEqual(receipt['status'], 'failed')
            self.assertEqual(receipt['requested_binding'], 'requested-binding')
            self.assertEqual(receipt['stage'], 'qualification')
            self.assertIn('synthetic missing joint receipt', receipt['error'])
            self.assertFalse(receipt['measurements_released'])
            self.assertNotIn('totals', receipt)
            self.assertNotIn('tokenizer', receipt)
            self.assertFalse(out.with_name('report.json.tmp').exists())
            with patch.object(e, 'ROOT', root), self.assertRaises(ValueError):
                e.main(['--binding', 'requested-binding', '--report', str(out)])


if __name__ == '__main__':
    unittest.main()
