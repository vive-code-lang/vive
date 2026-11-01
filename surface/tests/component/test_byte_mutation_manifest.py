"""Byte mutation expectations remain separate from compiler-created artifacts."""
import json
from pathlib import Path
import unittest

HERE=Path(__file__).parents[1]/'libraries/borrowed-bytes/av1'


class ByteMutationManifest(unittest.TestCase):
    def test_frozen_controls_keep_original_literals_and_the_separate_invalid_kind(self):
        original=json.loads((HERE/'header-cases.json').read_text())
        frozen=json.loads((HERE/'mutations.json').read_text())
        windows={row['id']:row for row in original['windows']}
        self.assertEqual(len(frozen['cases']),6)
        self.assertEqual({row['id'] for row in frozen['cases']},set(original['admitted_mutations']))
        for row in frozen['cases']:
            if row['provider']=='real':
                intended=windows[row['case']]
                expected=dict(ok=not intended.get('trap',False),words=intended.get('words',[]))
            else:
                self.assertEqual(row['provider'],'invalid-kind')
                self.assertEqual(row['intended'],dict(ok=False,words=[]))
                expected=row['intended']
            self.assertNotEqual(row['wrong'],expected)
        self.assertIn('set kind 16',(HERE/'invalid-kind.vive').read_text())


if __name__=='__main__':unittest.main()
