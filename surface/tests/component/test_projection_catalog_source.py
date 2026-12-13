"""Replay count selections, including changed providers and guarded discards."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tools.native_frontend import request

TESTS = Path(__file__).resolve().parents[1]
HERE = TESTS / 'projection-catalog'
ORDER = TESTS / 'host-ordering'
PROVIDER = ORDER / 'algorithm/provider.vive'
SOURCE = HERE / 'counts.vive'


def replace_body(text, history):
    header = text.index('pub proc ' + history['accessor'] + ' ')
    start = text.index('\n', header) + 1
    end = text.index('\nend\n', start) + 1
    return text[:start] + history['replacement_body'] + text[end:]


class ProjectionCatalogSource(unittest.TestCase):
    def test_selected_and_discarded_counts(self):
        inputs = json.loads((ORDER / 'behavior.json').read_text())['cases']
        subjects = {row['id']: row for row in inputs}
        plan = json.loads((ORDER / 'algorithm/controlled-source-plan.json').read_text())['histories']
        histories = {row['id']: row for row in plan}
        cases = json.loads((HERE / 'cases.json').read_text())['cases']
        raw = PROVIDER.read_text()
        # Preserve the file graph so all callers resolve the same host identities.
        root = TESTS.parents[1]
        with tempfile.TemporaryDirectory() as tmp:
            def copy(path):
                target = Path(tmp) / path.relative_to(root)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(path.read_text())
                return target

            copy(root / 'core/bench/defradb-ordering/host.vive')
            source = copy(SOURCE)
            provider = copy(PROVIDER)
            for row in cases:
                with self.subTest(row=row['id']):
                    key = row['provider_history']
                    provider.write_text(replace_body(raw, histories[key]) if key else raw)
                    subject = subjects[row['input']]
                    reply = request('run', path=source, entry='select',
                                    inputs=[row['mode'], subject['order'], subject['index']])
                    tag = row['source']['alternative']
                    expected = {'status': 'err', 'result': None} if tag == 'domain-trap' else {
                        'status': 'ok', 'result': {'tag': tag, 'payload': row['source']['payload']}}
                    self.assertEqual(reply['observation'], expected)
