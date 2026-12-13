"""Two import paths meet at the same public header declaration."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.fixtures.byte_records import CORE, GRAPH, replay
from surface.tests.native import Diagnostic, load


class RecordByteModules(unittest.TestCase):
    def test_imported_reader_and_policy_share_the_captured_value(self):
        replay(GRAPH / 'client.vive', 'byte-modules')

    def test_public_record_and_result_export_without_exposing_private_imports(self):
        client = GRAPH / 'client.vive'
        for entry in ('leak', 'inspect', 'capture', 'policy.pack'):
            with self.subTest(entry=entry):
                run = subprocess.run([CORE / '.lake/build/bin/nativeC', 'export', client, entry, 'vive_read'],
                                     stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
                if entry in ('leak', 'inspect'):
                    self.assertEqual(run.returncode, 0, run.stderr)
                else:
                    self.assertNotEqual(run.returncode, 0)
                    self.assertIn('unknown procedure', run.stderr)

    def test_shape_edits_are_seen_by_both_consumers(self):
        with tempfile.TemporaryDirectory() as temp:
            work = Path(shutil.copytree(GRAPH, Path(temp) / 'typed'))
            client, shapes = work / 'client.vive', work / 'shapes.vive'
            before = load(client).api('snapshot')
            text = shapes.read_text()
            for source, reason in (
                (text.replace('pub record Header', 'record Header'), "does not export 'Header'"),
                (text + 'record Borrowed input:bytes\n', 'borrowed byte view'),
            ):
                shapes.write_text(source)
                with self.assertRaisesRegex(Diagnostic, reason):
                    load(client)
                shapes.write_text(text)
                self.assertEqual(load(client).api('snapshot'), before)

            shapes.write_text(text + 'pub record Twin first second:u8 derive copy forget\n')
            policy = work / 'policy.vive'
            policy.write_text(policy.read_text().replace('pack(header:Header)', 'pack(header:shapes.Twin)'))
            with self.assertRaisesRegex(Diagnostic, 'expected .*Twin, found .*Header'):
                load(client)


if __name__ == '__main__':
    unittest.main()
