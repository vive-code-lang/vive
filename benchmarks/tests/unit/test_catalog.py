import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from benchmarks import catalog


class Catalog(unittest.TestCase):
    def test_kernel_keys_remain_unique_across_groups(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(catalog, "MODULE", Path(tmp)):
            for group in ("queues", "slices"):
                directory = Path(tmp) / "cases" / group / "scan"
                directory.mkdir(parents=True)
                (directory / "case.toml").write_text(
                    f'source = "{group}.vive"\nprocedure = "scan"\n'
                    f'description = "Scan {group}"\nevidence = "{group}.md"\ncases = []\n'
                )

            with self.assertRaisesRegex(ValueError, "duplicate kernel key 'scan'"):
                catalog.load_catalog()
