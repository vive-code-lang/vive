"""Pure/fake-counter regressions; no actual receipt or token qualification.

Synthetic strict-validator stand-ins test orchestration only. Real production
measurement still requires all three complete raw receivers and frozen objects.
"""
from copy import deepcopy
from contextlib import redirect_stderr
from importlib import import_module
import json
from io import StringIO
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch


account = import_module('surface.tests.host-ordering.algorithm.ablation.accounting.account')


class FakeCounter:
    def __init__(self, divisor):
        self.divisor = divisor
        self.calls = []

    def encode_ordinary(self, text):
        self.calls.append(text)
        return [0] * (len(text) // self.divisor + 1)


def synthetic_reports(frozen):
    review = frozen['review']
    shared = review['unchanged_shared_objects']
    before = dict(shared, **{row['path']: row['before'] for row in review['changed_shared_objects']})
    after = dict(shared, **{row['path']: row['after'] for row in review['changed_shared_objects']})
    commands = [dict(label=label, **deepcopy(row)) for label, row in review['identities'].items()]
    core = dict(source_revision=review['before']['source_revision'],
        core_tools_built_from=review['before']['core_tools_built_from'], source_objects=before,
        commands=deepcopy(commands), environment=deepcopy(review['environment']), synthetic_witness=True)
    main = dict(source_revision=review['after']['source_revision'],
        core_tools_built_from=review['after']['core_tools_built_from'], source_objects=after,
        commands=deepcopy(commands), environment=deepcopy(review['environment']), source_files=['six synthetic closures'],
        tools=dict(python='/synthetic/python', lake='/synthetic/lake', rustc='/synthetic/rustc', target='synthetic'),
        synthetic_witness=True)
    controlled = deepcopy(main)
    controlled.update(source_revision='1' * 40, core_tools_built_from='1' * 40)
    controlled['source_objects'][account.CONTROL_VALIDATOR] = '2' * 40
    controlled['source_objects'][account.CONTROL_RUNNER] = '6' * 40
    value = dict(format='ablation-controlled-accounting-binding-1', source_revision='1' * 40,
        core_tools_built_from='1' * 40,
        validator=dict(path=account.CONTROL_VALIDATOR, revision='1' * 40, git_blob='2' * 40),
        receipt=dict(path='docs/synthetic-controlled.json', git_blob='3' * 40))
    binding = dict(revision='4' * 40, path='docs/synthetic-binding.json', git_blob='5' * 40,
                   value=value, archived=deepcopy(controlled))
    return main, controlled, core, binding


class AblationAccounting(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frozen = account.inputs()

    def test_fake_counts_use_fourteen_whole_files_and_independent_prefix(self):
        counters = {name: FakeCounter(divisor) for name, divisor in zip(account.ENCODINGS, (7, 11))}
        result = account.count_sources(self.frozen, counters)
        self.assertEqual(len(result['files']), 15)
        for name, counter in counters.items():
            self.assertEqual(len(counter.calls), 15)
            self.assertEqual(counter.calls[-1].encode(), self.frozen['files']['K'][:1576])
        self.assertEqual(result['files']['Q0']['utf8_bytes'], 10)
        self.assertEqual(result['files']['W']['tokens'], result['files']['W2']['tokens'])
        self.assertEqual(result['reuse_extrapolation'], 'not-performed')
        self.assertEqual(result['target_attainment'], 'not-assessed')

    def test_complete_scope_arithmetic_and_diagnostic_limits(self):
        counters = {name: FakeCounter(7) for name in account.ENCODINGS}
        result = account.count_sources(self.frozen, counters)
        paired = result['scopes']['paired_policy_and_Count_actual_files']
        self.assertEqual(paired['totals']['A0M']['files'], ['L0M', 'Q0', 'W', 'P', 'H'])
        self.assertEqual(paired['totals']['A2']['files'], ['L2', 'W2', 'P', 'H'])
        self.assertEqual(paired['totals']['Core_A']['files'], ['K', 'P', 'H'])
        for arm in account.ARMS:
            for name in account.ENCODINGS:
                total = sum(result['files'][file]['tokens'][name] for file in paired['totals'][arm]['files'])
                self.assertEqual(paired['totals'][arm]['tokens'][name], total)
                fraction = paired['fractions'][arm][name]['Core_over_Surface']
                self.assertEqual((fraction['numerator'], fraction['denominator']), (paired['totals']['Core_A']['tokens'][name], total))
        primary = result['scopes']['actual_primary_loaded_closure']
        self.assertFalse(primary['cross_language_ratios_released'])
        self.assertEqual(primary['fractions'], {})
        self.assertIn('diagnostic', result['scopes']['root_component_diagnostic']['scope'])
        self.assertEqual([row['treatment'] for row in result['contrasts']['module']['paired_policy_and_Count_actual_files']], ['A1M', 'A2', 'A3', 'A3'])

    def test_bad_count_inputs_fail_before_fake_counter(self):
        for kind in ('bytes', 'inventory', 'manifest'):
            frozen = deepcopy(self.frozen)
            if kind == 'bytes': frozen['files']['L0'] += b'\n'
            if kind == 'inventory': frozen['files']['extra'] = b'extra'
            if kind == 'manifest': frozen['manifest']['scopes']['actual_primary_loaded_closure']['ratios'] = True
            counter = FakeCounter(7)
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                account.count_sources(frozen, {name: counter for name in account.ENCODINGS})
            self.assertEqual(counter.calls, [])

    def test_fixed_object_and_tool_review_accepts_only_exact_pairs(self):
        main, controlled, core, binding = synthetic_reports(self.frozen)
        self.assertEqual(account.compatibility(core, main, self.frozen['review'])['shared_objects'], 26)
        for mutation in ('object', 'extra', 'tool', 'status', 'bool', 'stream', 'environment'):
            changed = deepcopy(main)
            if mutation == 'object': changed['source_objects']['core'] = 'f' * 40
            if mutation == 'extra': changed['source_objects'].pop('surface/tools')
            if mutation == 'tool': changed['commands'][0]['argv'][0] = '/different/lake'
            if mutation == 'status': changed['commands'][0]['returncode'] = 1
            if mutation == 'bool': changed['commands'][0]['returncode'] = False
            if mutation == 'stream': changed['commands'][0]['stdout'] = None
            if mutation == 'environment': changed['environment']['RUSTUP_AUTO_INSTALL'] = '1'
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                account.compatibility(core, changed, self.frozen['review'])

    def test_controlled_binding_rejects_wrong_pins_code_or_archive(self):
        main, controlled, core, binding = synthetic_reports(self.frozen)
        account.validate_binding(controlled, binding, main)
        for key in ('source_revision', 'core_tools_built_from', 'archive', 'validator'):
            changed = deepcopy(binding)
            if key in ('source_revision', 'core_tools_built_from'): changed['value'][key] = 'f' * 40
            if key == 'archive': changed['archived']['synthetic_witness'] = False
            if key == 'validator': changed['value']['validator']['path'] = 'unapproved.py'
            with self.subTest(key=key), self.assertRaises(ValueError):
                account.validate_binding(controlled, changed, main)

    def test_binding_loader_is_immutable_and_module_whitelisted(self):
        main, controlled, core, binding = synthetic_reports(self.frozen)
        def frozen(revision, path):
            if path == binding['path']: return binding['git_blob'], json.dumps(binding['value']).encode()
            if path == binding['value']['receipt']['path']: return '3' * 40, json.dumps(controlled).encode()
            raise ValueError('unexpected synthetic read')
        with patch.object(account, 'frozen_file', side_effect=frozen):
            loaded = account.load_binding(binding['revision'] + ':' + binding['path'])
            self.assertEqual(loaded['archived'], controlled)
            binding['value']['validator']['path'] = 'arbitrary.py'
            with self.assertRaises(ValueError): account.load_binding(binding['revision'] + ':' + binding['path'])
        for bad in ('HEAD:path', 'f' * 40 + ':/absolute', 'f' * 40 + ':../escape'):
            with self.assertRaises(ValueError): account.load_binding(bad)
        with patch.object(account, 'import_module') as imported:
            with self.assertRaises(ValueError):
                account._validator(dict(path='arbitrary.py', revision='1' * 40, git_blob='2' * 40), {})
            imported.assert_not_called()

    def test_all_strict_receivers_are_called_and_controlled_gets_full_main(self):
        main, controlled, core, binding = synthetic_reports(self.frozen)
        actual_frozen = account.frozen_file
        def files(revision, path):
            if path == self.frozen['review']['after']['receipt']: return 'a' * 40, json.dumps(main).encode()
            if path == self.frozen['review']['before']['receipt']: return 'b' * 40, json.dumps(core).encode()
            return actual_frozen(revision, path)
        called = []
        def validator(spec, report, **kwargs):
            def check(value, *arguments):
                account.require(value.get('synthetic_witness') is True, 'synthetic receiver refuses missing evidence')
                called.append((spec['path'], arguments))
                return dict(synthetic=True)
            contracts = (lambda: []) if spec['path'].endswith('comparison_evidence.py') else (lambda: {'synthetic': True})
            return SimpleNamespace(validate_report=check, contracts=contracts)
        with patch.object(account, 'frozen_file', side_effect=files), patch.object(account, '_validator', side_effect=validator):
            account.qualify(main, controlled, core, binding, self.frozen)
            self.assertEqual(len(called), 3)
            self.assertIs(called[1][1][-1], main)
            controlled['synthetic_witness'] = False; binding['archived'] = deepcopy(controlled)
            with self.assertRaises(ValueError): account.qualify(main, controlled, core, binding, self.frozen)

    def test_counter_loader_cannot_run_before_qualification_finishes(self):
        counter_loader = Mock(side_effect=AssertionError('counter loaded too early'))
        main, controlled, core, binding = synthetic_reports(self.frozen)
        paths = dict(main=Path('main'), controlled=Path('controlled'), core_a=Path('core'))
        with patch.object(account, 'read_receipt', side_effect=[main, controlled, core]), \
                patch.object(account, 'load_binding', return_value=binding), \
                patch.object(account, 'qualify', side_effect=ValueError('incomplete raw receipt')):
            with self.assertRaises(ValueError): account.measure(paths, 'unused', counter_loader=counter_loader)
        counter_loader.assert_not_called()

    def test_validator_refuses_changed_current_bytes_before_import(self):
        spec = self.frozen['manifest']['behavior_prerequisites']['main36']['validator']
        report = dict(source_revision=spec['revision'], source_objects={spec['path']: spec['git_blob']})
        with patch.object(account, 'read_regular', return_value=b'changed Python bytes'), \
                patch.object(account, 'import_module') as imported:
            with self.assertRaisesRegex(ValueError, 'current validator bytes differ'):
                account._validator(spec, report)
            imported.assert_not_called()

    def test_validator_refuses_unreviewed_package_initializer_before_import(self):
        spec = self.frozen['manifest']['behavior_prerequisites']['main36']['validator']
        blob, raw = account.frozen_file(spec['revision'], spec['path'])
        report = dict(source_revision=spec['revision'], source_objects={spec['path']: blob})
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = root / spec['path']; path.parent.mkdir(parents=True); path.write_bytes(raw)
            (root / 'surface/__init__.py').write_text('raise RuntimeError("must never import")\n')
            def git(*args):
                self.assertEqual(args, ('status', '--porcelain', '--', spec['path']))
                return b''
            with patch.object(account, 'ROOT', root), patch.object(account, 'git', side_effect=git), \
                    patch.object(account, 'import_module') as imported:
                with self.assertRaisesRegex(ValueError, 'unreviewed Python package initializer'):
                    account._validator(spec, report)
                imported.assert_not_called()

    def test_json_duplicates_and_fraction_types_refuse_under_optimized_python(self):
        with self.assertRaises(ValueError): account.decode('{"a":1,"a":2}')
        with self.assertRaises(ValueError): account._fraction(1, 0)
        with self.assertRaises(ValueError): account._fraction(True, 1)
        with self.assertRaises(ValueError): account.decode('{"a":NaN}')
        with self.assertRaises(ValueError): account.decode('{"a":1e999}')
        self.assertEqual(account.immutable('0' * 40), '0' * 40)

    def test_cli_failure_retains_request_without_measurements_or_overwrite(self):
        # Only ignored owned scratch files and read-only Git guards are used.
        # The synthetic failed gate performs no receipt/compiler/token work.
        # This synthetic output needs ignored scratch, never prior private state.
        with tempfile.TemporaryDirectory(dir=account.ROOT / '.local') as temporary:
            owned = Path(temporary)
            output = owned / 'failed'
            argv = ['--main', 'synthetic-main', '--controlled', 'synthetic-controlled',
                    '--core-a', 'synthetic-core', '--controlled-binding', 'synthetic-binding', '--output', str(output)]
            actual_git = account.git
            implementation = Path(account.__file__).resolve().relative_to(account.ROOT).as_posix()
            def git(*args):
                if args == ('status', '--porcelain', '--', implementation, account.MANIFEST, account.REVIEW):
                    return b''  # Only this new file's deliberate uncommitted-development guard is simulated.
                return actual_git(*args)
            def failed_measure(paths, binding, *, progress):
                progress('synthetic-main36-prerequisite')
                raise ValueError('synthetic incomplete prerequisite')
            with patch.object(account, 'OWNED', owned), \
                    patch.object(account, 'git', side_effect=git), \
                    patch.object(account, 'measure', side_effect=failed_measure) as measured, \
                    redirect_stderr(StringIO()):
                self.assertEqual(account.main(argv), 1)
                measured.assert_called_once()
            raw = (output / 'report.json').read_bytes()
            report = json.loads(raw)
            self.assertEqual(report['status'], 'failed')
            self.assertFalse(report['measurements_released'])
            self.assertNotIn('measurements', report)
            self.assertEqual(report['requested']['controlled'], 'synthetic-controlled')
            self.assertEqual(report['stage'], 'synthetic-main36-prerequisite')
            self.assertEqual(report['error'], 'ValueError: synthetic incomplete prerequisite')
            self.assertEqual(report['source_revision'], actual_git('rev-parse', 'HEAD').decode().strip())
            with patch.object(account, 'OWNED', owned), self.assertRaises(ValueError):
                account.main(argv)
            self.assertEqual((output / 'report.json').read_bytes(), raw)


if __name__ == '__main__':
    unittest.main()
