"""An imported error record survives changes in success width."""
from pathlib import Path
import unittest

from surface.tests.records.checked import replay
from surface.tools.native_frontend import Diagnostic, request

SOURCE = Path(__file__).resolve().parents[1] / 'records/outcomes/errors/convert.vive'


class RecordResultErrors(unittest.TestCase):
    def test_widen_and_narrow_success_without_changing_refusal(self):
        replay(self, SOURCE, {
            'CASES.json': {'P01-error-transport-down': 'down', 'P02-error-transport-up': 'up'}
        })

    def test_error_payload_must_retain_its_nominal_type(self):
        source = '''import "produce.vive" as f (Count, Result, Wide)
record Other code:f.Code at:f.At retry:bool derive copy forget
fn changed(n:Wide):Result<Count,Other> => f.narrow(n, false)?
pub fn read(n:Wide):Wide
  match changed(n)?
    Err(e) => return Wide(e.at)
    Ok(k) => return Wide(k)
'''
        with self.assertRaisesRegex(Diagnostic, 'Other'):
            request('check', path=SOURCE, source=source)
