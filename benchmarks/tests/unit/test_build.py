from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import sys
import unittest
from unittest.mock import patch

from benchmarks.build import command, export_flags, library_modules


class BuildCommandTests(unittest.TestCase):
    def test_failure_reports_the_tool_diagnostic_and_build_summary(self):
        script = (
            "import sys\n"
            "sys.stdout.write('native linker diagnostic')\n"
            "print('build failed', file=sys.stderr)\n"
            "sys.exit(1)\n"
        )
        with self.assertRaises(RuntimeError) as raised:
            command([sys.executable, "-I", "-S", "-c", script])

        lines = str(raised.exception).splitlines()
        self.assertIn("native linker diagnostic", lines)
        self.assertIn("build failed", lines)

    def test_explicit_provider_wins_for_workload_and_library_imports(self):
        with TemporaryDirectory() as temp, patch("benchmarks.build.ROOT", Path(temp).resolve()) as checkout:
            root, kit = checkout / "core/std", checkout / "sdk"
            for path in (root, kit):
                (path / "native").mkdir(parents=True)
                (path / "sample.vive").touch()
                (path / "native/sample.vive").touch()
            (root / "unused.vive").touch()
            provider = "core/std/native/sample.vive"
            case = SimpleNamespace(module_choices=[("core/std/sample.vive", provider)],
                                   assembly=[provider], trusted_modules=[])
            args = export_flags(case, library_modules(kit, checkout / "before"))
            choices = {args[i + 1].resolve(): args[i + 2].resolve() for i, flag in enumerate(args)
                       if flag == "--use-module"}
            trusted = args[args.index("--trust-asm-module") + 1].resolve()
            self.assertEqual(trusted, kit / "native/sample.vive")
            for path in (root, kit):
                self.assertEqual(choices[path / "sample.vive"], trusted)
            entry = choices[root / "unused.vive"]
            missing = entry.read_text().strip().removeprefix("import ")
            self.assertEqual((entry.parent / missing).resolve(), kit / "unused.vive")
