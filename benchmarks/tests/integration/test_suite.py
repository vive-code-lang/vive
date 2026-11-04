import contextlib
import io
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from benchmarks import __main__ as cli
from benchmarks import suite
from benchmarks.catalog import Case, case_rows


class MaintainedSuite(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        manifest = self.root / "suite.toml"
        manifest.write_text(f"""
[[workload]]
area = "core"
name = "records"
cases = ["record-short", "record-fit"]

[[workload]]
area = "stdlib"
name = "owned"
cases = ["owned-grow"]

[[study]]
area = "core"
id = "probe"
purpose = "Observe a complete child command"
cwd = {json.dumps(str(self.root))}
argv = ["python3", "probe.py", "original"]
""")
        self.enterContext(patch.object(suite, "MANIFEST", manifest))
        self.cases = {
            name: Case(name, name.split("-")[0], name, "items", 1, 1)
            for name in ("owned-grow", "record-fit", "record-short", "record-extra")
        }

    def output(self, args):
        with contextlib.redirect_stdout(io.StringIO()) as output:
            cli.main(args)
        return output.getvalue()

    def test_fresh_native_selection_and_study_launch(self):
        kernels = {case.kernel: SimpleNamespace(description=case.kernel) for case in self.cases.values()}
        with patch.object(cli, "load_catalog", return_value=(kernels, self.cases)):
            listing = self.output(["list"])
            self.assertEqual([line.split()[0] for line in listing.splitlines()],
                             ["record-short", "record-fit", "owned-grow"])
            self.assertIn("record-extra", self.output(["list", "record-*"]))
            with patch.object(cli, "prepare") as prepare:
                self.output(["prepare", "--area", "core", "--out", str(self.root / "prepared")])
                self.assertEqual([case.name for case in prepare.call_args.args[2]], ["record-short", "record-fit"])

        (self.root / "probe.py").write_text(
            "import json, sys\nfrom pathlib import Path\n"
            "Path('argv.json').write_text(json.dumps(sys.argv[1:]))\n")
        self.assertIn("probe", self.output(["study", "--area", "core"]))
        self.assertEqual(self.output(["study", "--area", "stdlib"]), "")
        self.output(["study", "probe", "--", "--input", "two words"])
        self.assertEqual(json.loads((self.root / "argv.json").read_text()), ["original", "--input", "two words"])
        with self.assertRaisesRegex(ValueError, "no maintained study"):
            self.output(["study", "historical-only"])

    def test_historical_lookup_distinguishes_current_commands(self):
        archived = {"id": "old", "source": "archive", "title": "Old experiment", "scope": "recorded",
                    "metrics": ["time"], "cases": [], "studies": ["probe", "retired"]}
        with patch.object(cli, "records", return_value=[archived]):
            details = self.output(["coverage", "--details"])
        self.assertIn("./benchmarks/bench study probe", details)
        self.assertIn("retired at ffe98f2425b0adddb0297842b127ad5673c5f71c", details)
        self.assertNotIn("./benchmarks/bench study retired", details)

    def test_saved_subset_and_measurement_duration(self):
        saved = self.root / "saved"
        saved.mkdir()
        rows = case_rows([self.cases["record-extra"], self.cases["record-fit"]])
        meta = {"cases": rows, "suite_revision": "fixture", "workload_dirty": False, "compilers": {}}
        (saved / "manifest.json").write_text(json.dumps(meta))
        products = {"record": {}}
        (saved / "build.json").write_text(json.dumps({"manifest": meta, "cases": rows,
                                                     "products": products, "toolchains": {}}))
        with (
            patch.object(cli, "host", return_value={}),
            patch.object(cli, "revision", return_value="fixture"),
            patch.object(cli, "check", return_value=({}, {})),
            patch.object(cli, "compile_native", return_value=(products, {})) as compile_native,
            patch.object(cli, "sample", return_value={}),
            patch.object(cli, "render"),
        ):
            checked = self.root / "checked"
            self.output(["check", "--prepared", str(saved), "--area", "core", "--out", str(checked)])
            self.assertEqual([case.name for case in compile_native.call_args.args[3]], ["record-fit"])
            normal = self.root / "normal"
            self.output(["run", "--built", str(saved), "--out", str(normal)])
            result = json.loads((normal / "results.json").read_text())
            self.assertEqual((list(result["results"]), result["blocks"], result["sample_ms"]),
                             (["record-fit"], 8, 1.0))
            focused = self.root / "focused"
            self.output(["run", "record-ex*", "--built", str(saved), "--out", str(focused),
                         "--blocks", "16", "--sample-ms", "3"])
            result = json.loads((focused / "results.json").read_text())
            self.assertEqual((list(result["results"]), result["blocks"], result["sample_ms"]),
                             (["record-extra"], 16, 3.0))
