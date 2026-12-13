"""Lazy selection of a record payload must settle both live leases."""
import json
import unittest

from surface.tests.fixtures.compound_scopes import SOURCE, compare, native_observer
from surface.tests.fixtures.packages import workspace
from surface.tools.native_frontend import Diagnostic, request

HERE = SOURCE.parent / 'record-payload-consumers'


def statement_selection(text):
    """Use statement matches instead of the two value matches in the worker."""
    lines = text.splitlines()
    for method in ('named_value', 'result_value'):
        at = lines.index(f'      picked:Score := match {method}(gate)?')
        arms = [arm.replace(' => ', ' => total = ') for arm in lines[at + 1:at + 3]]
        lines[at:at + 4] = [f'      match {method}(gate)?', *arms]
    return '\n'.join(lines) + '\n'


def observers(shape):
    named = 'true' if shape == 'named' else 'false'
    # The existing two-file observer calls selectors 3 and 4.
    return ''.join(f'''
pub fn observe_{selector}(gate:Gate, mode:Mode) -> tag payload:word
  match run(gate, mode, {named}, {manual})?
    Ok(n) => return 0, word(n)
    Err(e) => return 1, word(e)
''' for selector, manual in [('keep', 'false'), ('replace', 'true')])


class RecordPayloadConsumers(unittest.TestCase):
    def test_selected_payload_and_original_cleanup_transcript(self):
        cases = json.loads((HERE / 'CASES.json').read_text())['rows']
        client = (HERE / 'score.vive').read_text().replace('../compound-failure-scopes/', '')
        for shape in ('result', 'named'):
            for source in (client, statement_selection(client)):
                with workspace() as work:
                    path, provider = work / 'score.vive', work / 'provider.vive'
                    provider.write_bytes((SOURCE / provider.name).read_bytes())
                    path.write_text(source + observers(shape))
                    binary = native_observer(work, path, provider)
                    for row in cases:
                        if row['shape'] != shape:
                            continue
                        with self.subTest(row=row['id'], expression=source == client):
                            policy = 'keep' if row['entry'] == 'run_keep' else 'replace'
                            expected = dict(row['expected'])
                            expected['status'] = 'returned' if expected.pop('returned') else 'trap'
                            compare(self, path, binary, row, policy, expected)

    def test_owning_payload_cannot_be_copied(self):
        source = '''import "../compound-failure-scopes/provider.vive" (Lease)
record Pair lease:Lease derive copy forget
'''
        with self.assertRaisesRegex(Diagnostic, 'derive copy'):
            request('check', path=HERE / 'score.vive', source=source)
