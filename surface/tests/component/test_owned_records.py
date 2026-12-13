"""An opaque product keeps its owning vector and nominal identity across imports."""
from ctypes import c_uint64 as Word
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from core.tests.integration.scalar_cases import Probe, check_probes

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "surface/tests/modules/composition"
BIN = ROOT / "core/.lake/build/bin"
PROVIDER = HERE / "owned.vive"
CLIENT = HERE / "parcel.vive"


def within(path):
    report = json.loads(subprocess.check_output([BIN / "declarations", "--within", path]))
    return {name: {row["name"]: row for row in report[name]} for name in ("nominals", "procedures")}


class OwnedRecords(unittest.TestCase):
    def test_private_metadata_range_and_owner_transfer(self):
        # The provider admits 17 despite the client's narrower Meta. 18 refuses after allocation.
        check_probes(CLIENT, [Probe("run", [Word], Word, [(0, 3), (11, 22), (17, 34), (18, None)])])

    def test_opaque_fields_are_visible_only_in_the_defining_file(self):
        local = within(PROVIDER)["nominals"]
        self.assertIn("copy", local["Stamp"]["derives"])
        data, stamp = local["Bundle"]["fields"]
        self.assertEqual((data["ty"]["kind"], stamp["ty"]["name"]), ("buffer", "Stamp"))
        client = within(CLIENT)
        owner = client["procedures"]["finish"]["formals"][0]
        self.assertEqual((owner["entry"], owner["ok"], owner["err"]), (True, False, False))
        private = client["nominals"][owner["ty"]["name"]]
        self.assertFalse(private["constructible"])
        self.assertFalse(private["fields"])

    def test_same_layout_cannot_supply_another_nominal_terminal(self):
        declaration = "opaque record Bundle data:vector.Vector<word> stamp:Stamp"
        spare = declaration.replace("Bundle", "Spare")
        with tempfile.TemporaryDirectory() as directory:
            provider, client = (Path(directory) / p.name for p in (PROVIDER, CLIENT))
            client.write_text(CLIENT.read_text())
            ids = []
            for order in ((declaration, spare), (spare, declaration)):
                text = PROVIDER.read_text().replace(declaration, "\n".join(order))
                provider.write_text(text + "\npub fn discard(take row:Spare)\n  drop row\n")
                procedures = within(client)["procedures"]
                ids.append([procedures[n]["formals"][0]["ty"] for n in ("finish", "owned.discard")])
            self.assertEqual(*ids)
            self.assertNotEqual(*ids[0])
            for original, replacement, reason in [
                ("make, finish", "make, finish, Bundle", "does not export 'Bundle'"),
                ("match move result", "alias := result\n  match move alias", "does not permit copying"),
                ("return finish(move row)?", "\n      let data:buffer<word>\n      unpack row data _\n      drop data\n      return 0",
                 "private to its module"),
                ("return finish(move row)?", "\n      owned.discard(move row)?\n      return 0",
                 "expected Spare, found Bundle"),
            ]:
                with self.subTest(reason=reason):
                    client.write_text(CLIENT.read_text().replace(original, replacement))
                    result = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(reason, result.stderr)
