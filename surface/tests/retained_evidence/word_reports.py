"""Shared corruption checks for retained word-call reports."""
from contextlib import contextmanager
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


class ReportCase:
    @classmethod
    def setUpClass(cls):
        cls.validator = import_module(cls.validator_module)
        cls.record = json.loads((ROOT / cls.report).read_text())
        cls.data = cls.record

    @contextmanager
    def corrupted(self, defect):
        with self.subTest(defect=defect):
            data = deepcopy(self.data)
            yield data
            with self.assertRaises((AssertionError, KeyError)):
                self.validator.validate(data)

    def test_complete_report(self):
        self.validator.validate(self.record)


class RuntimeReportCase(ReportCase):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.data = cls.validator.expand(cls.record)

    def test_archive_round_trip(self):
        self.assertEqual(self.validator.expand(self.validator.archive(self.data)), self.data)

    def test_missing_coverage(self):
        for section in ('commands', 'subjects'):
            with self.corrupted(section) as data:
                data[section].pop()
        with self.corrupted('guard-case') as data:
            data['subjects'][0]['cases'].pop()

    def test_false_admission_and_weaker_sanitizers(self):
        with self.corrupted('admission') as data:
            surface = data['surface'][0]
            surface['public_admission'] = True
            command = next(c for c in data['commands'] if c['label'] == surface['subject'] + '-emit')
            reply = json.loads(command['stdout'])
            reply['public_admission'] = True
            command['stdout'] = json.dumps(reply)
        with self.corrupted('sanitizer') as data:
            command = next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))
            command['argv'].remove('-fno-sanitize-recover=all')

    def test_wrong_native_answer(self):
        with self.corrupted('native answer') as data:
            row = next(r for r in data['runs'] if r['receiver'] == 'native')
            row['observed'][0]['words'][0] ^= 1
            command = next(c for c in data['commands'] if c['label'] == row['subject'] + '-' + row['mode'])
            command['stdout'] = '\n'.join(json.dumps(v) for v in row['observed']) + '\n'

    def test_invalid_pool_reference(self):
        data = deepcopy(self.record)
        data['runs'][0]['observed_receipt'] = False
        with self.assertRaises(AssertionError):
            self.validator.expand(data)


class MutationReportCase(ReportCase):
    def test_missing_admission_or_observation(self):
        for section in ('programs', 'commands', 'runs'):
            with self.corrupted(section) as data:
                data[section].pop()

    def test_changed_answers_cannot_report_detection(self):
        with self.corrupted('intended') as data:
            data['runs'][0]['intended'] = deepcopy(data['runs'][0]['observed'])
        with self.corrupted('observed') as data:
            row = data['runs'][0]
            row['observed'] = deepcopy(row['intended'])
            command = next(c for c in data['commands'] if c['label'] == row['subject'] + '-reference')
            command['stdout'] = json.dumps(row['observed']) + '\n'
        with self.corrupted('detected') as data:
            data['runs'][0]['detected'] = False

    def test_weakened_builds_programs_and_authority(self):
        with self.corrupted('sanitizer') as data:
            command = next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))
            command['argv'].remove('-fno-sanitize-recover=all')
        with self.corrupted('program') as data:
            data['programs'][0]['mutated_core'] = data['programs'][0]['ordinary_core']
        with self.corrupted('map-authority') as data:
            data['programs'][0]['mappings'] = data['programs'][0]['ordinary_mappings']
        with self.corrupted('admission') as data:
            data['normal_admission'] = True
