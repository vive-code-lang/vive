"""Exercise direct, captured and forwarded host calls with the original inputs."""
import json
from pathlib import Path
import unittest

from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / 'host-ordering'


def rows(file):
    return json.loads((HERE / file).read_text())['cases']


class HostSource(unittest.TestCase):
    def test_ordering_on_borrowed_roots(self):
        forward = """import "../../../core/bench/defradb-ordering/host.vive" as roots (Index, Order)
import "ordering.vive" as host
pub fn forward(index:Index, order:Order):host.Reply => host.through_core(order, index)?
"""
        for row in rows('behavior.json'):
            expected = {'status': 'ok', 'result': {'tag': 'Ok', 'payload': [row['expected']['code']]}}
            inputs = [row['order'], row['index']]
            for entry in ('direct', 'captured', 'through_core', 'forward'):
                with self.subTest(row=row['id'], entry=entry):
                    if entry == 'forward':
                        result = request('run', path=HERE / 'forward.vive', source=forward,
                                         entry=entry, inputs=inputs[::-1])
                    else:
                        result = request('run', path=HERE / 'ordering.vive', entry=entry, inputs=inputs)
                    self.assertEqual(result['observation'], expected)

    def test_guard_both_outcome_payloads_even_when_discarded(self):
        subjects = {r['id']: r for r in rows('provider-cases.json') + rows('behavior.json')}
        plan = json.loads((HERE / 'source-plan.json').read_text())['semantic_sets']
        for entry, cases in plan.items():
            if entry == 'ordering_reply':
                continue
            for row in cases:
                with self.subTest(entry=entry, row=row['id']):
                    subject = subjects[row['id']]
                    inputs = [subject['order']]
                    if entry == 'unused_roots':
                        inputs.append(subject['index'])
                    result = request('run', path=HERE / 'outcomes.vive', entry=entry, inputs=inputs)
                    outcome = row['source']['outcome']
                    payload = row['source']['payload']
                    if outcome == 'result-domain-trap':
                        expected = {'status': 'err', 'result': None}
                    elif entry == 'unused_roots' or entry.startswith('ignore_'):
                        expected = {'status': 'ok', 'result': payload[0]}
                    else:
                        expected = {'status': 'ok', 'result': {'tag': outcome.title(), 'payload': payload}}
                    self.assertEqual(result['observation'], expected)
