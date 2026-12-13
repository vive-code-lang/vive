"""Run the independent package histories against one cache per program."""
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
