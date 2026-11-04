from functools import partial
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import venv

from benchmarks.suite import study


class StudyImports(unittest.TestCase):
    def test_receiver_uses_its_own_sibling_under_safe_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ambient = root / "ambient"
            ambient.mkdir()
            (ambient / "fixture_data.py").write_text("value = 'ambient'\n")
            (root / "fixture_data.py").write_text("value = 'local'\n")
            receiver = root / "run.py"
            receiver.write_text(
                "import sys\nfrom fixture_data import value\nassert value == 'local'\n"
                "if sys.argv[1:] == ['read-only']:\n    assert sys.dont_write_bytecode\n"
            )
            environment = root / "runtime"
            venv.EnvBuilder(symlinks=True).create(environment)
            python = environment / "bin/python"
            packages = Path(subprocess.check_output(
                [python, "-I", "-c", "import sysconfig; print(sysconfig.get_path('purelib'))"], text=True).strip())
            startup = root / "site-started"
            (packages / "study_startup.pth").write_text(
                f"import pathlib; pathlib.Path({str(startup)!r}).touch()\n")
            subprocess.run([python, "-I", "-c", "pass"], check=True)
            self.assertTrue(startup.exists())
            startup.unlink()

            child_env = {**os.environ, "PYTHONSAFEPATH": "1", "PYTHONPATH": str(ambient)}
            child = partial(subprocess.run, env=child_env)
            with patch("benchmarks.suite.sys.executable", str(python)), \
                 patch("benchmarks.suite.subprocess.run", child):
                for flags in ([], ["-I"], ["-I", "-S"], ["-I", "-S", "-B"]):
                    with self.subTest(flags=flags):
                        argv = ["python3", *flags, str(receiver)]
                        row = {"id": "fixture", "cwd": ".", "argv": argv}
                        with patch("benchmarks.suite.entries", return_value=[row]):
                            study("fixture", [], ["read-only"] if "-B" in flags else [])
                        self.assertFalse(startup.exists())


    def test_external_program_forwards_arguments_and_exit_status(self):
        row = {"id": "external", "cwd": ".", "argv": ["/bin/sh", "-c", 'exit "$1"', "external"]}
        with patch("benchmarks.suite.entries", return_value=[row]), self.assertRaises(SystemExit) as raised:
            study("external", [], ["7"])
        self.assertEqual(raised.exception.code, 7)
