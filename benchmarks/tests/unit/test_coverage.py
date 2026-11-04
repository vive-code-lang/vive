import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from benchmarks import coverage


class ComponentDiscovery(TestCase):
    def test_mixed_family_preserves_separate_components_and_linked_controls(self):
        with TemporaryDirectory() as temporary:
            module = Path(temporary)
            registry = module / "coverage"
            registry.mkdir()
            rows = [
                {"id": "codec", "title": "Codec", "components": ["core", "ffmpeg"], "cases": ["control"]},
                {"id": "editor", "title": "Editor", "components": ["surface"], "cases": []},
                {"title": "Storage", "components": ["defradb"], "replay": {"argv": ["storage-study"]}},
            ]
            (registry / "mixed.json").write_text(json.dumps(rows))
            with patch.object(coverage, "MODULE", module):
                def ids(*areas):
                    return [row["id"] for row in coverage.records(areas)]

                self.assertEqual(ids("mixed"), ["codec", "editor", "mixed-storage"])
                self.assertEqual(ids("mix*"), ids("mixed"))
                self.assertEqual(ids("compiler"), ["codec", "editor"])
                self.assertEqual(ids("ports"), ["codec", "mixed-storage"])
                self.assertEqual(ids("core", "ffmpeg"), ["codec"])
                self.assertEqual(coverage.in_areas({"control": 1, "unrelated": 2}, ["ports"]), {"control": 1})
