"""A filtered source patch must select the same member inside an ignored Git cache."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from benchmarks.source_patches import apply_patch, source_cache


class SourcePatchesTest(unittest.TestCase):
    def test_filtered_members_in_checkout(self):
        patch = b"--- a/codec.c\n+++ b/codec.c\n@@ -1 +1 @@\n-stock\n+checked\n"
        with tempfile.TemporaryDirectory() as temporary:
            repo = Path(temporary)
            subprocess.run(["git", "init", "--quiet", repo], check=True)
            (repo / ".gitignore").write_text("cache/\n")
            source = repo / "cache" / "actor"
            source.mkdir(parents=True)
            (source / "codec.c").write_text("stock\n")
            flag = "--include=codec.c"

            recovered = source_cache(source, "registered", [(source, patch, flag)])
            self.assertNotEqual(recovered, source)
            recovered.mkdir(parents=True)
            (recovered / "codec.c").write_text("stock\n")
            apply_patch(recovered, patch, flag)
            self.assertEqual((recovered / "codec.c").read_text(), "checked\n")
            self.assertEqual((source / "codec.c").read_text(), "stock\n")
