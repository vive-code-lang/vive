"""A match inside a private caller retains its original snapshot and cleanup order."""
import unittest

from surface.tests.fixtures.lease_snapshots import PAYLOADS, check, client, replay

SELECTION = """
fn safe(value:Payload, trip:bool):Payload
  guard !trip
  return value
fn choose(val value:Payload, gate:Gate, mode:Mode):Payload
  saved := value
  value = replace()?
  selected:Payload := match try leases.probe(gate)
    ok(_) => safe(saved,mode == 1)?
    err(_) => safe(other()?,mode == 2)?
  kept := selected
  selected = replace()?
  return kept
fn selected(saved:Payload, gate:Gate, mode:Mode) => score(choose(saved,gate,mode)?)?
"""


class PrivateMatchCallers(unittest.TestCase):
    def test_selected_arms_and_cleanup_of_outstanding_owners(self):
        replay('private-match-callers', SELECTION)

    def test_explicit_public_contract_allows_the_same_body(self):
        for shape in PAYLOADS:
            text = client(shape, SELECTION)
            for declaration in ('record Pair', 'variant Payload', 'type Payload', 'domain Positive', 'fn choose'):
                text = text.replace(declaration, 'pub ' + declaration)
            result = check(text)
            self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == '__main__':
    unittest.main()
