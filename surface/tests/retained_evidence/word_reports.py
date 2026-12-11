"""Shared corruption checks for retained word-call reports."""
from contextlib import contextmanager
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def edit_row(data, section, matches=None):
    """Detach one row before changing a shallow copy of a retained report."""
    rows = data[section] = data[section].copy()
    index = next(i for i, row in enumerate(rows) if matches(row)) if matches else 0
    rows[index] = deepcopy(rows[index])
    return rows[index]


def edit_command(data, label):
    return edit_row(data, 'commands', lambda row: row['label'] == label)


def weaken_sanitizer(data):
    command = edit_row(data, 'commands', lambda row: row['label'].endswith('-sanitized-build'))
    command['argv'].remove('-fno-sanitize-recover=all')


class ReportCase:
    @classmethod
    def setUpClass(cls):
        cls.validator = import_module(cls.validator_module)
        cls.record = json.loads((ROOT / cls.report).read_text())
        cls.data = cls.record

    @contextmanager
    def corrupted(self, defect):
        """Replace top-level fields directly. Use edit_row for nested changes."""
        with self.subTest(defect=defect):
            data = dict(self.data)
            yield data
            with self.assertRaises((AssertionError, KeyError)):
                self.validator.validate(data)

    def test_complete_report(self):
        self.validator.validate(self.record)


class RuntimeReportCase(ReportCase):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.data = cls.validator.receipts.view(cls.record)

    def test_archive_round_trip(self):
        self.assertEqual(self.validator.expand(self.validator.archive(self.data)), self.data)

    def test_missing_coverage(self):
        for section in ('commands', 'subjects'):
            with self.corrupted(section) as data:
                data[section] = data[section][:-1]
        with self.corrupted('guard-case') as data:
            edit_row(data, 'subjects')['cases'].pop()

    def test_false_admission_and_weaker_sanitizers(self):
        with self.corrupted('admission') as data:
            surface = edit_row(data, 'surface')
            surface['public_admission'] = True
            command = edit_command(data, surface['subject'] + '-emit')
            reply = json.loads(command['stdout'])
            reply['public_admission'] = True
            command['stdout'] = json.dumps(reply)
        with self.corrupted('sanitizer') as data:
            weaken_sanitizer(data)

    def test_wrong_native_answer(self):
        with self.corrupted('native answer') as data:
            row = edit_row(data, 'runs', lambda r: r['receiver'] == 'native')
            row['observed'][0]['words'][0] ^= 1
            command = edit_command(data, row['subject'] + '-' + row['mode'])
            command['stdout'] = '\n'.join(json.dumps(v) for v in row['observed']) + '\n'

    def test_invalid_pool_reference(self):
        data = dict(self.record)
        edit_row(data, 'runs')['observed_receipt'] = False
        with self.assertRaises(AssertionError):
            self.validator.expand(data)


class MutationReportCase(ReportCase):
    def test_missing_admission_or_observation(self):
        for section in ('programs', 'commands', 'runs'):
            with self.corrupted(section) as data:
                data[section] = data[section][:-1]

    def test_changed_answers_cannot_report_detection(self):
        with self.corrupted('intended') as data:
            row = edit_row(data, 'runs')
            row['intended'] = deepcopy(row['observed'])
        with self.corrupted('observed') as data:
            row = edit_row(data, 'runs')
            row['observed'] = deepcopy(row['intended'])
            command = edit_command(data, row['subject'] + '-reference')
            command['stdout'] = json.dumps(row['observed']) + '\n'
        with self.corrupted('detected') as data:
            edit_row(data, 'runs')['detected'] = False

    def test_weakened_builds_programs_and_authority(self):
        with self.corrupted('sanitizer') as data:
            weaken_sanitizer(data)
        with self.corrupted('program') as data:
            row = edit_row(data, 'programs')
            row['mutated_core'] = row['ordinary_core']
        with self.corrupted('map-authority') as data:
            row = edit_row(data, 'programs')
            row['mappings'] = row['ordinary_mappings']
        with self.corrupted('admission') as data:
            data['normal_admission'] = True
