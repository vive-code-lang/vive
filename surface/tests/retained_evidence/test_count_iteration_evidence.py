"""Retained finite count-loop receipt; corruption checks are not new execution."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

receiver = import_module('surface.tests.count-iteration.runtime')
ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'docs/research/results/surface-count-iteration'


class CountIterationEvidence(unittest.TestCase):
    record = 'runtime.json.gz'
    summary_key = 'baseline_runtime'
    source = '376cc4d5115b839305af1cd0b219fe2cd7a99b8a'
    build = '179578946cf9074a283773a67e0926e39afc8b2d'

    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((HERE / cls.record).read_bytes())
        cls.report = receiver.decode(cls.raw.decode())
        cls.contracts = receiver.contracts()
        cls.plan = receiver.obligations(cls.report['tools'], cls.contracts)

    def test_exact_source_scope_and_complete_receipt(self):
        summary = json.loads((HERE / 'summary.json').read_text())[self.summary_key]
        self.assertEqual(len(self.raw), summary['uncompressed_bytes'])
        self.assertEqual((HERE / self.record).stat().st_size, summary['compressed_bytes'])
        self.assertEqual(self.report['source_revision'], self.source)
        self.assertEqual(self.report['core_tools_built_from'], self.build)
        self.assertEqual(receiver.validate_report(self.report, self.contracts), summary['coverage'])
        self.assertEqual(self.report['recovered_allocated_bytes'], 297394176)
        self.assertEqual(self.report['recovered_bytes'], summary['cleanup']['recovered_bytes'])
        self.assertEqual(self.report['remaining_outputs'], summary['cleanup']['remaining'])
        self.assertEqual(len(self.report['cleanup']), 80)

    def test_failed_attempts_remain_distinct(self):
        first = receiver.decode(gzip.decompress((HERE / 'first-runtime-prerequisite.json.gz').read_bytes()).decode())
        second = receiver.decode(gzip.decompress((HERE / 'first-native-build-failure.json.gz').read_bytes()).decode())
        self.assertEqual(first['status'], 'failed-count-iteration')
        self.assertEqual(first['commands'], [])
        self.assertEqual(second['status'], 'failed-count-iteration')
        self.assertEqual(len(second['commands']), 58)
        self.assertEqual(second['commands'][-1]['returncode'], -11)
        self.assertIn('overflowed its stack', second['commands'][-1]['stderr'])
        for key in ('core', 'map', 'rust', 'observer'):
            self.assertEqual(second['artifacts'][0][key], self.report['artifacts'][0][key])

    def test_changed_outcomes_provenance_or_cleanup_cannot_pass(self):
        def command(data, kind):
            index = next(i for i, spec in enumerate(self.plan) if spec['kind'] == kind)
            return data['commands'][index]
        def native(data):
            row = command(data, 'native'); value = json.loads(row['stdout'])
            value['words'] = [1]; row['stdout'] = json.dumps(value)  # Frozen first result is zero.
        def scalar(data):
            command(data, 'reference-word')['stdout'] = '{"status":"ok","result":1}'
        def host(data):
            row = command(data, 'reference'); value = json.loads(row['stdout'])
            value[0]['words'] = []; row['stdout'] = json.dumps(value)
        def snapshot(data):
            index = next(i for i, spec in enumerate(self.plan)
                         if spec['kind'] == 'snapshot' and spec['unit']['host'])
            value = json.loads(data['commands'][index]['stdout']); value['sources'].pop()
            data['commands'][index]['stdout'] = json.dumps(value)
        mutations = [native, scalar, host, snapshot,
            lambda d: d['environment'].pop('RUST_MIN_STACK'),
            lambda d: d['git_commands'][d['commands'][0]['guard_before'] - 2].__setitem__('cwd', '/elsewhere'),
            lambda d: d['source_objects'].__setitem__('core', '0' * 40),
            lambda d: d['cleanup'][0].__setitem__('removed', False),
            lambda d: d.__setitem__('remaining_outputs', ['$RUN_ROOT/unretired.bin']),
            lambda d: d['commands'].pop()]
        for index, mutate in enumerate(mutations):
            with self.subTest(mutation=index), self.assertRaises(ValueError):
                changed = deepcopy(self.report); mutate(changed)
                receiver.validate_report(changed, self.contracts)


class CoreC100CountIterationEvidence(CountIterationEvidence):
    record = 'runtime-core-0e10.json.gz'
    summary_key = 'latest_runtime'
    source = '9c49a73937b407134d49b872149c1260254c9dca'
    build = '0e10d74fad9868d0a910bfa7f7fd34a0c08e8610'


if __name__ == '__main__':
    unittest.main()
