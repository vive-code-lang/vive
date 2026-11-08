"""Selected host files retain their file type and link policies across races."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.tools import edit, provider_snapshot
from surface.tools.checked_snapshot import SnapshotUnavailable, decode_snapshot


def replace_with_fifo(path):
    path.unlink()
    os.mkfifo(path)


def read_replacement(case, path):
    text = 'original provider\n'
    path.write_text(text)
    try:
        if case in ('edit', 'edit-hardlink'):
            lstat = Path.lstat

            def replace_after_preflight(leaf):
                info = lstat(leaf)
                if case == 'edit-hardlink':
                    other = leaf.with_name('other.vive')
                    other.write_text(text)
                    leaf.unlink()
                    os.link(other, leaf)
                else:
                    replace_with_fifo(leaf)
                return info

            with patch.object(Path, 'lstat', replace_after_preflight):
                edit.read_source(path)
        else:
            envelope = dict(version=1, entry=str(path), sources=[[str(path), text]])
            if case == 'provider':
                baseline = provider_snapshot.decode_sources(path, envelope)
            else:
                envelope['interface'] = dict(procedures=[], nominals=[])
                baseline = decode_snapshot(path, envelope)
            replace_with_fifo(path)
            baseline.check_bytes()
    except edit.EditError as error:
        return error.code
    except SnapshotUnavailable as error:
        return error.reason
    return 'accepted'


@unittest.skipUnless(hasattr(os, 'mkfifo'), 'requires a local FIFO')
class SelectedFileIO(unittest.TestCase):
    def test_selected_leaf_replacements_refuse_without_a_fifo_writer(self):
        root = Path(__file__).resolve().parents[3]
        for case, expected in [('edit', 'E_FILE'), ('edit-hardlink', 'E_FILE'), ('provider', 'E_STALE'),
                               ('checked', 'provider-changed')]:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                path = Path(directory).resolve() / 'selected.vive'
                command = [sys.executable, *(['-O'] if sys.flags.optimize else []),
                           '-B', __file__, '--probe', case, str(path)]
                result = subprocess.run(command, env={**os.environ, 'PYTHONPATH': str(root)},
                                        check=True, capture_output=True, text=True, timeout=2)
                self.assertEqual(result.stdout.strip(), expected)

    def test_provider_rejects_an_empty_device_even_when_its_bytes_match(self):
        path = Path(os.devnull).resolve()
        envelope = dict(version=1, entry=str(path), sources=[[str(path), '']])
        with self.assertRaises(edit.EditError) as error:
            provider_snapshot.decode_sources(path, envelope)
        self.assertEqual(error.exception.code, 'E_STALE')
        with self.assertRaises(SnapshotUnavailable) as error:
            decode_snapshot(path, {**envelope, 'interface': dict(procedures=[], nominals=[])})
        self.assertEqual(error.exception.reason, 'provider-changed')


if __name__ == '__main__':
    if sys.argv[1:2] == ['--probe']:
        print(read_replacement(sys.argv[2], Path(sys.argv[3])))
    else:
        unittest.main()
