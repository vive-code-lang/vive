"""Frozen literal/transport checks, without compiler or target execution."""
from copy import deepcopy
from importlib import import_module
from pathlib import Path
import unittest


contract = import_module('surface.tests.resources.count-iteration.contract')
PACKET = Path(__file__).resolve().parents[3] / contract.HERE


class CountResourceContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.contexts = contract.contexts(lambda path: (PACKET / path).read_text())

    def row(self, identifier):
        rows = [row for item in self.contexts if item['treatment'] == 'candidate'
                for row in item['rows'] if row['id'] == identifier]
        self.assertEqual(len(rows), 1)
        return deepcopy(rows[0])

    def test_full_plan_has_75_distinct_histories_and_36_exact_ABIs(self):
        units = contract.units(self.contexts)
        self.assertEqual(len(self.contexts), 16)
        self.assertEqual(len(units), 36)
        self.assertEqual(sum(len(unit['rows']) for unit in units), 300)
        self.assertEqual(len(contract.MODES) * sum(len(unit['rows']) for unit in units), 900)
        ids = [row['id'] for item in self.contexts if item['treatment'] == 'candidate'
               for row in item['rows']]
        self.assertEqual((len(ids), len(set(ids))), (75, 75))
        self.assertEqual({(len(unit['rows'][0]['inputs']), unit['outputs'], unit['macro'])
                          for unit in units}, {
            (3, 3, 'VIVE_OBSERVER_REPORT'), (3, 1, 'VIVE_OBSERVER_PREHEADER'),
            (1, 1, 'VIVE_OBSERVER_M1')})

    def test_report_codec_includes_the_zero_unused_secondary_word(self):
        expected = contract.native_expected(self.row('zero-iterations'))
        self.assertEqual(expected['words'], [0, 0, 0])
        self.assertEqual(expected['outputs_before'], [91, 92, 93])
        self.assertEqual(expected['outputs_after'], [0, 0, 0])
        self.assertEqual(expected['events'], ['open:ok', 'close:ok'])
        self.assertEqual(expected['physical'], dict(live_before_open=0, live_after_open=1,
            live_at_each_read=[], live_before_close=1, live_after_close=0,
            read_and_close_use_exact_opened_file=True, logical_native_token=1))

    def test_malformed_selected_close_keeps_trap_sentinels_and_finalizes_once(self):
        expected = contract.native_expected(self.row('B13'))
        self.assertIs(expected['ok'], False)
        self.assertEqual(expected['words'], [])
        self.assertEqual(expected['outputs_after'], [91, 92, 93])
        self.assertEqual(expected['events'][-1], 'close:err:64')
        self.assertEqual((expected['close_attempts'], expected['finalizations'], expected['live']), (1, 1, 0))

    def test_preheader_and_unused_resource_have_distinct_absent_events(self):
        refused = contract.native_expected(self.row('E2-open-error-zero-is-local-count-zero'))
        self.assertEqual(refused['words'], [0])
        self.assertEqual(refused['events'], ['open:err:0'])
        self.assertEqual((refused['physical']['live_before_open'], refused['physical']['live_after_open']), (0, 0))
        self.assertIsNone(refused['physical']['live_before_close'])
        unused = contract.native_expected(self.row('M1-n0'))
        self.assertEqual(unused['words'], [0])
        self.assertEqual(unused['events'], [])
        self.assertIsNone(unused['physical']['live_before_open'])
        self.assertIsNone(unused['physical']['logical_native_token'])
        self.assertEqual(contract.native_arguments(self.row('M1-n18446744073709551615')),
                         [2**64-1] + [0] * 10)

    def test_inconsistent_frozen_sentinels_and_liveness_are_refused(self):
        for edit in ('after', 'unchanged', 'live'):
            row = self.row('zero-iterations')
            extension = row['observer_extension']
            if edit == 'after':
                extension['public_output_sentinels']['after'][2] = 99
            elif edit == 'unchanged':
                extension['public_output_sentinels']['unchanged'] = True
            else:
                extension['physical_liveness']['live_after_entry'] = 1
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                contract.native_expected(row)

    def test_json_duplicate_keys_and_boolean_word_confusion_fail_closed(self):
        with self.assertRaises(ValueError):
            contract.decode('{"ok":true,"ok":false}')
        with self.assertRaises(ValueError):
            contract.same({'word': False}, {'word': 0}, 'word type changed')
        def bad_read(path):
            text = (PACKET / path).read_text()
            if path == 'legacy/observations.json':
                data = contract.decode(text)
                data['cases'][0]['inputs'][0] = True
                import json
                return json.dumps(data)
            return text
        with self.assertRaises(ValueError):
            contract.contexts(bad_read)


if __name__ == '__main__':
    unittest.main()
