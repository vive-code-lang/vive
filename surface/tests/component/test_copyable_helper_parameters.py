"""Repeated value parameters preserve old payloads through lease cleanup."""
import unittest

from surface.tests.fixtures.lease_snapshots import PAYLOADS, check, client, replay

SELECTION = """
fn leaf(val value:Payload, trip:bool):Score
  saved := value
  value = replace()?
  guard !trip
  return score(saved)?
fn relay(value:Payload, trip:bool):Score
  first := leaf(value,false)?
  second := leaf(value,trip)?
  return first + second
fn selected(saved:Payload, gate:Gate, mode:Mode):Score
  return match try leases.probe(gate)
    ok(_) => relay(saved,mode == 1)?
    err(_) => relay(other()?,mode == 2)?
"""


class CopyableHelperParameters(unittest.TestCase):
    def test_released_owners_and_saved_payloads(self):
        replay('copyable-helper-parameters', SELECTION)

    def test_overwriting_a_parameter_requires_a_private_copy(self):
        for shape in PAYLOADS:
            text = client(shape, SELECTION)
            for mode, reason in (('', "'value' is read-only"), ('edit ', "Pass 'edit value'"),
                                 ('take ', "Pass 'move value'")):
                with self.subTest(shape=shape, mode=mode):
                    result = check(text.replace('fn leaf(val value', 'fn leaf(' + mode + 'value'))
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(reason, result.stderr)


if __name__ == '__main__':
    unittest.main()
