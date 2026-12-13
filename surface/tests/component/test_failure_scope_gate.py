"""Check both exits of provider operations before accepting an owning client."""
from importlib import import_module
from pathlib import Path
import tempfile
import unittest

from surface.tools.native_frontend import Diagnostic, request

replay = import_module("surface.tests.resources.failure-scope.modules.check")


class FailureScopeGate(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.source, self.provider, _ = replay.stage(Path(directory.name))

    def test_missing_provider_cannot_supply_authority(self):
        self.provider.unlink()
        with self.assertRaises(Diagnostic) as error:
            request("check", path=self.source)
        self.assertEqual(error.exception.code, "S_IMPORT")

    def test_a_valid_provider_can_return_custody_on_refusal(self):
        source = self.provider.read_text()
        start, end = source.index("pub proc take_choice"), source.index("pub proc close_choice")
        retains = """pub proc take_choice in owner:HeldChoice value?:word code?:word ok value err owner code
  set code 2
  return err
end
"""
        self.provider.write_text(source[:start] + retains + source[end:])
        request("check", path=self.provider)
        # The caller assumed that take_choice consumed its input on both exits.
        with self.assertRaisesRegex(Diagnostic, "'second' must be vacant"):
            request("check", path=self.source)

    def test_early_success_must_settle_the_older_owner(self):
        policy = self.source.with_name("policy.vive")
        transfer = "          if try invoke p.take_choice(first"
        policy.write_text(policy.read_text().replace(transfer, "          if x > 0 return Ok(17)\n" + transfer))
        for operation in ("check", "emit-core-export"):
            with self.subTest(operation=operation), self.assertRaisesRegex(Diagnostic, "'first' must be vacant"):
                request(operation, path=self.source, entry="replace")
