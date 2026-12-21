"""Exercise an installed Vive SDK across edits with fresh and reused caches."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest


def package(root, name, dependency=None):
    path = root / name
    path.mkdir()
    manifest = f'[package]\nlanguage="1"\nname="{name}"\nversion="1"\n'
    if dependency:
        manifest += f'[dependencies]\n{dependency}="../{dependency}"\n'
    (path / 'vive.toml').write_text(manifest)
    return path / 'lib.vive'


class PackageReplay(unittest.TestCase):
    def test_retarget_and_undo(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        rates = package(root, 'rates')
        relay = package(root, 'relay', 'rates')
        buyer = package(root, 'buyer', 'relay')
        buyer.write_text('import relay (quote)\npub fn main():word => quote() + 1\n')

        # At retarget both answers coincide. Later edits distinguish a stale
        # dependency on the old worker from a stale copy of the new one.
        steps = [
            ('initial', 7, 7, 'first', 8),
            ('unchanged', 7, 7, 'first', 8),
            ('retarget', 7, 7, 'other', 8),
            ('edit old', 9, 7, 'other', 8),
            ('edit selected', 9, 30, 'other', 31),
            ('break', 9, 30, 'missing', None),
            ('repair', 9, 30, 'first', 10),
            ('undo', 7, 7, 'first', 8),
        ]
        for index, (step, first, other, selected, expected) in enumerate(steps):
            if index == 0 or (first, other) != steps[index - 1][1:3]:
                rates.write_text(f'pub fn first():word => {first}\npub fn other():word => {other}\n')
            if index == 0 or selected != steps[index - 1][3]:
                relay.write_text(f'pub import rates ({selected} as quote)\n')
            replies = []
            for cache in ('warm', f'cold-{index}'):
                run = subprocess.run(['vive', 'package', 'run', buyer.parent, '--cache',
                                      root / cache, '--entry', 'main'], capture_output=True, text=True)
                context = (step, cache, run.stdout, run.stderr)
                if expected is None:
                    self.assertEqual(run.returncode, 1, context)
                    self.assertIn('S_IMPORT', run.stderr, context)
                    self.assertIn('missing', run.stderr, context)
                    replies.append(run.stderr)
                else:
                    self.assertEqual(run.returncode, 0, context)
                    result = json.loads(run.stdout)['result']
                    self.assertEqual(result, expected, context)
                    replies.append(result)
            self.assertEqual(*replies, msg=step)


if __name__ == '__main__':
    unittest.main()
