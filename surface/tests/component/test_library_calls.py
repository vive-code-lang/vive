"""Exercise checked calls against the word, singleton and writeback oracles."""
import json
from pathlib import Path
import unittest

from surface.tests.libraries.oracle import corpus
from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

ROOT = Path(__file__).resolve().parents[1] / 'libraries'


class LibraryCalls(unittest.TestCase):
    def replay(self, file, rows, source=None, snapshot=False):
        call = {'path': ROOT / file}
        if source is not None:
            call['source'] = source
        tags = ('Passed', 'Refused') if snapshot else ('Ok', 'Err')
        for row in rows:
            entry, values, expected = row['entry'], row['inputs'], row['expected']
            with self.subTest(entry=entry, values=values):
                args = dict(call, entry=entry, inputs=encode(values))
                if any(n > 7 for n in values) or (snapshot and len(values) == 2 and values[1] > 2):
                    self.assertEqual(expected['status'], 'trap')
                    with self.assertRaises(Diagnostic) as error:
                        request('run', **args)
                    self.assertEqual(error.exception.code, 'S_INPUT')
                    continue
                actual = request('run', **args)['observation']
                if expected['status'] == 'trap':
                    self.assertEqual(actual, {'status': 'err', 'result': None})
                else:
                    tag, *payload = expected['words']
                    self.assertEqual(actual, {'status': 'ok', 'result': {'tag': tags[tag], 'payload': payload}})

    def test_shared_slots_and_value_isolation(self):
        self.replay('words.vive', corpus())

    def test_nullary_arms_can_supply_a_singleton(self):
        rows = json.loads((ROOT / 'singletons/cases.json').read_text())['cases']
        self.replay('singletons/finish.vive', rows)

    def test_provider_can_consume_a_copy_on_either_exit(self):
        tape = json.loads((ROOT / 'writeback/cases.json').read_text())
        for witness in tape['core_writeback_witness']:
            observed = request('run', path=ROOT / 'writeback/library.vive', entry='witness', inputs=witness['inputs'])
            self.assertEqual(observed['observation'], {'status': 'ok', 'result': witness['expected']['words']})
        client = (ROOT / 'writeback/observe.vive').read_text()
        for provider in ('library', '../consumed-words/ok', '../consumed-words/err', '../consumed-words/both'):
            with self.subTest(provider=provider):
                source = client.replace('"library.vive"', f'"{provider}.vive"')
                self.replay('writeback/observe.vive', tape['cases'], source, snapshot=True)

    def test_caller_cannot_hide_a_missing_result_or_import_a_private_provider(self):
        source = (ROOT / 'words.vive').read_text()
        for callee, reason in [('ambiguous', 'binding for each field'), ('hidden', 'hidden')]:
            with self.subTest(callee=callee), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=ROOT / 'words.vive', source=source.replace('raw.probe', 'raw.' + callee))
