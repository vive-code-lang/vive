"""Run the independent package histories against one cache per program."""
import ctypes as c
import json
import shutil

from surface.tests.fixtures.packages import ROOT, PackageCase, workspace

GENERIC = ROOT / "surface/tests/inference/private-numeric-generics"


def plan(folder, name):
    return json.loads((folder / (name + ".json")).read_text())["steps"]


class PrivateIntegerPackages(PackageCase):
    def check_steps(self, folder, source_name, steps, versions):
        with workspace() as root:
            shutil.copyfile(folder / "vive.toml", root / "vive.toml")
            source = root / source_name
            for row in steps:
                with self.subTest(case=row["id"]):
                    source.write_text(versions[row["source"]])
                    op = row.get("command", "run")
                    if op != "run":
                        self.invoke(root, op, root, expected=row.get("expected_exit", 0))
                        continue
                    entry = row["entry"]
                    args = list(map(str, row["inputs"]))
                    if entry.startswith("template_auxiliary.pick_"):
                        args = ["true" if row["inputs"][0] else "false"]
                    invalid = row["id"] == "caller-restored-invalid-input"
                    result = self.invoke(root, "run", root, "--entry", entry, "--inputs", *args,
                                         expected=1 if invalid else 0)
                    if invalid:
                        self.assertIn("S_INPUT", result)
                    else:
                        self.assertEqual(result, row["expected"])

    def test_body_and_caller_changes_preserve_nominal_bounds(self):
        original = (GENERIC / "candidate.vive").read_text()
        folder = GENERIC / "package"
        self.check_steps(folder, "bump-cache.vive", plan(folder, "PLAN"), {
            "concrete": (GENERIC / "concrete-control.vive").read_text(),
            "original": original,
            "min": original.replace("a < b", "a > b"),
            "wide-count": original.replace("run_count(a b:Count):Count", "run_count(a b:Byte):Byte"),
            "lexical-shadow": (folder / "lexical-shadow.vive").read_text(),
        })

    def test_reused_instance_checks_the_changed_callers_domain(self):
        folder = GENERIC / "package"
        original = (folder / "bump-cache.vive").read_text()
        self.check_steps(folder, "bump-cache.vive", plan(folder, "BUMP-CACHE"), {
            "original": original,
            "changed": original.replace("run_count(n:Count):Count", "run_count(n:Byte):Byte"),
        })

    def test_changed_auxiliary_contract_is_revalidated(self):
        folder = GENERIC / "auxiliary"
        original = (folder / "candidate.vive").read_text().replace("arithmetic trap", "arithmetic checked")
        self.check_steps(folder, "candidate.vive", plan(folder / "package", "PLAN"), {
            "original": original,
            "wrong-auxiliary": original.replace("value:T, extra:Count", "value:T, extra:Byte"),
        })

    def test_object_only_caller_can_forward_read_only_inputs(self):
        with workspace() as root:
            provider, client = root / "library", root / "client"
            provider.mkdir()
            client.mkdir()
            shutil.copyfile(GENERIC / "package/vive.toml", provider / "vive.toml")
            shutil.copyfile(GENERIC / "candidate.vive", provider / "bump-cache.vive")
            self.invoke(root, "pack", provider, "--no-summaries", "-o", root / "numbers.vpkg")
            provider.rename(root / "offline")
            (client / "vive.toml").write_text("""[package]
language = "1"
name = "client"
version = "1"
sources = ["source.vive"]

[dependencies]
numeric_templates = {artifact = "../numbers.vpkg"}

[exports]
run_count = "vive_run_count"
run_byte = "vive_run_byte"
""")
            (client / "source.vive").write_text("""import numeric_templates.generic_max as g
pub fn run_count(a b:g.Count):g.Count => g.run_count(a, b)?
pub fn run_byte(a b:g.Byte):g.Byte => g.run_byte(a, b)?
""")
            library = root / "client.so"
            self.invoke(root, "build", client, "-o", library)
            lib = c.CDLL(str(library))
            histories = json.loads((GENERIC / "package/NATIVE-ARCHIVE.json").read_text())["histories"]
            for row in histories:
                with self.subTest(case=row["id"]):
                    call = getattr(lib, "vive_" + row["entry"])
                    call.restype = c.c_bool
                    out = c.c_uint64(2**64 - 2)
                    ok = call(*map(c.c_uint64, row["inputs"]), c.byref(out))
                    self.assertEqual((ok, out.value), (row["expected"]["ok"], row["expected"]["raw_words"][0]))
