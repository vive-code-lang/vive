"""A tag named Value belongs to its variant, even beside a private Value helper."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from core.tests.integration.scalar_cases import CORE
from surface.tests.inference.contexts.replay import HERE, corpus, replay


class InferenceContexts(unittest.TestCase):
    def test_checked_and_isolated_entries(self):
        for root in (HERE, HERE / 'isolated'):
            for item, cases, source in corpus(root):
                with self.subTest(source=item['source'], entry=item['entry']):
                    replay(root, item, cases, source)

    def test_helper_name_and_return_type_do_not_capture_a_tag(self):
        for item, cases, source in corpus(HERE):
            with self.subTest(source=item['source'], entry=item['entry']):
                if item['source'].startswith('unknown'):
                    source = source.replace('Value(val report:s.Report):s.N', 'Value(val report:s.Report):s.Box')
                    source = source.replace('Value(n) => return n', 'Value(n) => return Boxed(n)')
                    source = source.replace('Empty => return 0', 'Empty => return Boxed(0)')
                else:
                    source = source.replace('fn Value(', 'fn convert(').replace('Value(s.make(', 'convert(s.make(')
                replay(HERE, item, cases, source)

    def test_changed_helper_reaches_the_operand(self):
        item, cases, source = next(row for row in corpus(HERE) if row[0]['entry'] == 'plus')
        case = next(c for c in cases if c['inputs'] == [2])
        source = source.replace('Value(n) => return n', 'Value(n) => return 0')
        changed = dict(case, expected=dict(status='returned', words=[0]))
        self.assertNotEqual(case['expected'], changed['expected'])
        replay(HERE, item, [changed], source)

    def test_bare_constructor_needs_a_destination_type(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'shapes.vive').write_bytes((HERE / 'shapes.vive').read_bytes())
            path = root / 'entry.vive'
            path.write_text('import shapes as s\npub fn run(n:s.N):s.Box\n  saved := Boxed(n)\n  return saved\n')
            proc = subprocess.run([CORE / '.lake/build/bin/vive', 'check', path], capture_output=True, text=True)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("unknown procedure 'Boxed'", proc.stderr)


if __name__ == '__main__':
    unittest.main()
