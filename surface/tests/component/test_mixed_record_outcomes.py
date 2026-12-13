"""Private mixed cases use a single nominal record in several positions."""
from pathlib import Path
import unittest

from surface.tests.fixtures.packages import workspace
from surface.tests.numeric.exports import check_exports, workers
from surface.tests.records.checked import replay
from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / 'records/outcomes/mixed'


def private_source():
    # Keep the weighted scorer identical across both nominal treatments.
    provider = (HERE / 'public/messages.vive').read_text().replace('\npub ', '\n')
    provider = provider.replace('\ndomain Wide', '\npub domain Wide')
    provider = provider.replace('record Right left:Small ready:bool derive copy forget', 'type Right = Left')
    client = (HERE / 'public/observe.vive').read_text().split('fn score', 1)[1]
    return provider + '\nfn score' + client


class MixedRecordOutcomes(unittest.TestCase):
    def test_private_cases_preserve_every_field_and_guard(self):
        with workspace() as work:
            source = work / 'mixed.vive'
            source.write_text(private_source())
            api = request('api', path=source, entry='run')
            self.assertEqual(set(api['domains']), {'Wide'})
            replay(self, source, {HERE / 'CASES.json': {'P01-private-mixed-fields': 'run'}})

    def test_three_large_record_payloads_keep_independent_snapshots(self):
        source = HERE / 'wide.vive'
        with workspace() as work:
            lib = workers(work, source, ['run'])
            for flag, expected in [(True, 17), (False, 19)]:
                with self.subTest(flag=flag):
                    result = request('run', path=source, entry='run', inputs=[flag])
                    self.assertEqual(result['observation'], dict(status='ok', result=expected))
                    check_exports(self, lib, 'run', [flag], [expected])
