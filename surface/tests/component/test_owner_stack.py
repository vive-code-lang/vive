"""Check ordered reads and settlement across three or four nested acquisitions."""
import json
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.fixtures.compound_scopes import CORE, SOURCE, STACK, compare, native_observer
from surface.tests.fixtures.packages import workspace
from surface.tests.native import Diagnostic, request


def stage(work, body):
    provider = work / 'provider.vive'
    provider.write_bytes((SOURCE / provider.name).read_bytes())
    (work / 'program.vive').write_text(body.replace('../compound-failure-scopes/', ''))
    client = work / 'observe.vive'
    client.write_bytes((STACK / client.name).read_bytes())
    return client, native_observer(work, client, provider)


class OwnerStack(unittest.TestCase):
    def test_file_results_effect_order_and_output_vacancy(self):
        body = (STACK / 'program.vive').read_text()
        with workspace() as work:
            client, binary = stage(work, body)
            for name in ('CASES.json', 'ENTRY-GUARDS.json'):
                for row in json.loads((STACK / name).read_text())['cases']:
                    with self.subTest(row=row['id']):
                        entry = 'keep' if row['entry'] == 'run3' else 'replace'
                        compare(self, client, binary, row, entry, row['expected'])

    def test_swapping_two_reads_changes_only_the_native_history(self):
        body = (STACK / 'program.vive').read_text()
        swapped = body.replace('next(edit a, Ok(63))', 'next(edit b, Ok(63))')
        swapped = swapped.replace('next(edit b, first)', 'next(edit a, first)')
        rows = json.loads((STACK / 'CASES.json').read_text())['cases']
        row = next(c for c in rows if c['id'] == 'four-minimum-success')
        events = list(row['expected']['events'])
        events[4], events[5] = events[5], events[4]
        with workspace() as work:
            client, binary = stage(work, swapped)
            compare(self, client, binary, row, 'replace', {**row['expected'], 'events': events})

    def test_two_takes_preserve_an_interleaved_view(self):
        calls = [Call('run', (), 7, owners=3)]
        for i in range(3):
            calls.append(Call('run', (), None, deny=i, attempts=i+1, owners=i))
        check_calls(STACK / 'transfer.vive', calls, CORE)

    def test_a_later_operand_cannot_consume_an_earlier_view(self):
        body = """fn inspect(view kept:owner, ignored:word):word => kept[0]
fn consume(take held:owner):word
  drop held
  return 0
fn relay(take held:owner):word => inspect(held, consume(move held))
"""
        with self.assertRaisesRegex(Diagnostic, "'owner' does not permit copying"):
            request('check', path='stale.vive', source=body)


if __name__ == '__main__':
    unittest.main()
