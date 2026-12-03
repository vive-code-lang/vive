from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from benchmarks import inputs


class ApplicationInputs(unittest.TestCase):
    def test_switch_pins_preserves_a_conflicting_local_edit(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        upstream = root / "upstream"
        body = upstream / "ports" / "ffmpeg" / "packet.vive"
        body.parent.mkdir(parents=True)
        (upstream / "README.md").write_text("application guide")
        git = ["git", "-C", upstream, "-c", "user.name=Test", "-c", "user.email=test@example.org"]
        subprocess.run([*git, "init", "-q"], check=True)
        revisions = []
        for version in ("first", "second"):
            body.write_text(version)
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "commit", "-qm", version], check=True)
            revisions.append(subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip())

        self.enterContext(patch.object(inputs, "ROOT", root))
        self.enterContext(patch.object(inputs, "repository", return_value=upstream.as_uri()))
        pins = self.enterContext(patch.dict(inputs.PINS, ffmpeg=revisions[0]))
        source = inputs.install("ffmpeg")
        packet = source / body.name
        self.assertEqual(sorted(source.iterdir()), [packet])
        self.assertEqual(packet.read_text(), "first")

        (source / "generated.vive").write_text("generated")
        self.assertEqual(list(inputs.tracked_paths(["ffmpeg"], "*.vive")), ["ports/ffmpeg/packet.vive"])

        pins["ffmpeg"] = revisions[1]
        packet.write_text("working copy")
        with self.assertRaises(RuntimeError):
            inputs.install("ffmpeg")
        self.assertEqual(packet.read_text(), "working copy")
        state = inputs.provenance(["ffmpeg"])["ffmpeg"]
        self.assertEqual((state["revision"], state["dirty"]), (revisions[0], True))
        shutil.move(source, root / "saved")
        inputs.install("ffmpeg")
        self.assertEqual(packet.read_text(), "second")
        self.assertFalse(inputs.provenance(["ffmpeg"])["ffmpeg"]["dirty"])
