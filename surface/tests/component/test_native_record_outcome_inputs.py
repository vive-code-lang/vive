"""Compound inputs retain their active payload and validate unused values."""
import json
from pathlib import Path
import unittest

from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).parents[1] / 'records/native-outcome-inputs'


def logical(value):
    if isinstance(value, dict):
        # Preserve malformed operands from the word tape. JSON has no
        # inactive slots, so extra padding appears as an unknown field.
        keys = {'payloads': 'payload', 'invalid_ready_word': 'ready', 'invalid_tag_word': 'tag'}
        return {keys.get(k, k): logical(v) for k, v in value.items()}
    if isinstance(value, list):
        return [logical(v) for v in value]
    return value


class NativeRecordOutcomeInputs(unittest.TestCase):
    def test_typed_records_and_variants_use_the_manual_values(self):
        for row in json.loads((HERE / 'CASES.json').read_text())['cases']:
            with self.subTest(case=row['id']):
                args = dict(path=HERE / 'consume.vive', entry=row['entry'], inputs=logical(row['logical_inputs']))
                expected = row['expected']
                if expected['status'] == 'trap':
                    with self.assertRaises(Diagnostic) as error:
                        request('run', **args)
                    self.assertEqual(error.exception.code, 'S_INPUT')
                else:
                    result = logical(expected['logical'])
                    self.assertEqual(request('run', **args)['observation'], {'status': 'ok', 'result': result})

    def test_conversion_of_a_computed_record_field_can_refuse(self):
        extra = {'value': -3, 'raw': 42, 'ready': False}
        for tag, fields, expected in [('Ok', [extra], {'status': 'err', 'result': None}),
                                      ('Err', [0], {'status': 'ok', 'result': {'tag': 'Have', 'payload': [extra]}})]:
            with self.subTest(tag=tag):
                args = [dict(tag=tag, payload=fields), 5, extra]
                row = request('run', path=HERE / 'consume.vive', entry='combine', inputs=args)
                self.assertEqual(row['observation'], expected)
