from pathlib import Path
import unittest

from scripts.migrate491.edits import Source


class Edits(unittest.TestCase):
    def test_reorder_arguments_and_preserve_nested_edits(self):
        src = Source(Path("f.vive"), '// π\r\nf(a, Word(b))')
        a = src.offset(2, 3)
        b = src.offset(2, 6)
        src.replace(b, b + 4, 'word')
        src.replace(a, b + 7, lambda render: render(b, b + 7) + ", " + render(a, a + 1))
        self.assertEqual(src.apply(), '// π\r\nf(word(b), a)')
        self.assertEqual(src.issues, [])

    def test_disagreeing_expansions_at_same_site_need_review(self):
        src = Source(Path("f.vive"), 'n = 1')
        for change in [':=', ':=', '=']:
            src.replace(2, 3, change)
        src.apply()
        self.assertEqual(len(src.issues), 1)
        self.assertIn('f.vive:1:3:', src.issues[0])
