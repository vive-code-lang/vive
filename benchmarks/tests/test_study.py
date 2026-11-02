import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import venv

from benchmarks.coverage import study


class StudyImports(unittest.TestCase):
    def test_receiver_uses_its_own_sibling_under_safe_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ambient = root / "ambient"
            ambient.mkdir()
            (ambient / "fixture_data.py").write_text("value = 'ambient'\n")
            (root / "fixture_data.py").write_text("value = 'local'\n")
            receiver = root / "run.py"
            receiver.write_text("from fixture_data import value\nassert value == 'local'\n")
            environment = root / "runtime"
            venv.EnvBuilder(symlinks=True).create(environment)
            python = environment / "bin/python"
            packages = Path(subprocess.check_output(
                [python, "-I", "-c", "import sysconfig; print(sysconfig.get_path('purelib'))"], text=True).strip())
            startup = root / "site-started"
            (packages / "sitecustomize.py").write_text(f"from pathlib import Path\nPath({str(startup)!r}).touch()\n")
            row = {"id": "fixture", "replay": {"cwd": ".", "argv": ["python3", str(receiver)]}}
            with patch("benchmarks.coverage.sys.executable", str(python)), \
                 patch.dict(os.environ, {"PYTHONSAFEPATH": "1", "PYTHONPATH": str(ambient)}):
                with patch("benchmarks.coverage.records", return_value=[row]):
                    in_progress = {"id": "unrelated", "studies": ["pending-export"]}
                    study([row, in_progress], "fixture", [])
            self.assertFalse(startup.exists())
