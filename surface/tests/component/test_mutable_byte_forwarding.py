"""Compare same-name forwarding and a bound seed with explicit byte calls."""
import json
import re

from surface.tests.fixtures.mutable_views import MUTABLE, ReborrowClient

CASES = json.loads((MUTABLE.parent / 'mutable-byte-forwarding/CASES.json').read_text())
SEEDED = """
pub fn seeded(input b):Result<byte_reborrow.Word,byte_reborrow.Code>
  return byte_reborrow.whole(.., a:5)?
"""


class MutableByteForwarding(ReborrowClient):
    def test_forwarding_and_the_seed_preserve_results_and_effects(self):
        source = re.sub(r'(return byte_reborrow\.\w+)\(edit input[^)]*\)', r'\1(..)', self.source)
        self.check_client(source + SEEDED, CASES)

    def test_named_overrides_must_fit_the_declared_roles_and_domains(self):
        for arg, reason in [('a:512', 'outside range'), ('a:true', 'type bool'),
                            ('a:5, a:6', 'unique names'), ('missing:5', 'forwarded range'),
                            ('input:5', 'edit input:mutbytes')]:
            with self.subTest(arg=arg):
                source = self.source.replace('whole(edit input, a, b)', f'whole(.., {arg})')
                self.rejects(self.client(source), reason)

    def test_forwarding_needs_a_visible_place_for_every_unbound_role(self):
        source = self.source + SEEDED.replace('.., a:5', '..')
        self.rejects(self.client(source), "no visible place 'a'")
