"""A shadowing scalar cannot redirect pending cleanup to a different slot."""
from collections import defaultdict
from importlib import import_module
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls

replay = import_module("surface.tests.resources.failure-scope.modules.check")


class FailureScopeExperiment(unittest.TestCase):
    def test_both_cleanup_policies_survive_a_shadowed_owner(self):
        with tempfile.TemporaryDirectory() as directory:
            source, provider, peer = replay.stage(Path(directory))
            policy = source.with_name("policy.vive")
            original = policy.read_text()
            # Zero can refuse here. The enclosing handler must still see
            # the second owner and the caller must then settle the first.
            shadow = "second:Value := x\n        checked := Zero(second)"
            self.assertIn("checked := Zero(x)", original)
            policy.write_text(original.replace("checked := Zero(x)", shadow))

            worlds = defaultdict(list)
            for policy_name, rows in replay.scopes.histories().items():
                for row in rows:
                    bad = row.get("provider_variant") == replay.scopes.BAD
                    model = dict(row, provider_variant="original") if bad else row
                    world = replay.reference.environment(model)
                    expected = replay.reference.expected_reference(row)
                    result = None if expected["kind"] == "trap" else [
                        int(expected["kind"] == "err"), expected["payload"]]
                    worlds[bad, world].append(Call(policy_name, tuple(row["input"][:5]), result,
                                                   deny=row["input"][5], attempts=expected["allocation_attempts"]))
            for (bad, world), calls in worlds.items():
                with self.subTest(malformed=bad, world=world):
                    replay.script(provider, peer, world, bad)
                    check_calls(source, calls, replay.CORE)
