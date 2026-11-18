"""One typed mutable root lends complementary windows only until the task join."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/concurrency/disjoint-byte-workers'


class DisjointByteWorkers(unittest.TestCase):
    core_admits = previous.UnchangedScalarMatch.core_admits

    def setUp(self):
        self.source = (PACKET/'source.vive').read_text()

    def checked(self, source=None):
        return load(PACKET/'source.vive', source=self.source if source is None else source)

    def test_typed_mutable_root_and_both_emitted_Core_modes(self):
        model = self.checked()
        fn = model.api('run')['functions']['run']
        self.assertEqual(fn['access'], {'input': 'edit'})
        self.assertEqual(fn['result'], {'Result': ['disjoint_byte_tasks.Total', 'disjoint_byte_tasks.Launch']})
        with tempfile.TemporaryDirectory() as temporary:
            for mode in ('inline', 'shared'):
                core, mapping = export(model, 'run', calls=mode)
                self.assertTrue(mapping)
                dispatch, = [line for line in core.splitlines() if line.strip().startswith('parallel ')]
                self.assertEqual(dispatch.count(' | '), 1)
                self.assertIn('root[0,pivot]', core)
                self.assertIn('root[pivot,tail]', core)
                self.assertIn('left:mutbytes right:mutbytes', core)
                target = Path(temporary)/(mode+'.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_noncomplementary_or_mismatched_pivot_and_extent_refuse(self):
        self.checked()
        rows = [
            self.source.replace('input[0..split]', 'input[0..split+1]'),
            self.source.replace('split:Index,a:Value', 'split:Index,other:Index,a:Value').replace(
                'input[0..split]', 'input[0..other]'),
            self.source.replace('extent:Index := Index(input.len);', 'extent:Index := 6;'),
            self.source.replace('extent:Index := Index(input.len);',
                                'extent:Index := Index(input.len); extent=0;'),
            self.source.replace('extent:Index := Index(input.len);',
                                'extent:Index := Index(input.len); alias:=extent;').replace(
                'input[split..extent]', 'input[split..alias]'),
        ]
        for candidate in rows:
            with self.subTest(source=candidate), self.assertRaises(Diagnostic) as caught:
                self.checked(candidate)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_mutable_access_is_confined_to_workers_and_settled_tail(self):
        postjoin = self.source.replace('background := await child;',
            'background := await child; if input.len>0 { input[0]=a; }')
        model = self.checked(postjoin)
        with tempfile.TemporaryDirectory() as temporary:
            for mode in ('inline', 'shared'):
                core, _ = export(model, 'run', calls=mode)
                target = Path(temporary)/(mode+'.vive'); target.write_text(core)
                self.core_admits(target)
        candidate = self.source.replace('  scope jobs {', '  input[0]=a;\n  scope jobs {')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(candidate)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
        candidate = self.source.replace('pub run(edit input:', 'pub run(view input:')
        with self.assertRaises(Diagnostic):
            self.checked(candidate)

    def test_closed_worker_calls_compose_and_observations_cannot_escape(self):
        start = self.source.index('paint(edit')
        stop = self.source.index('\npub run', start)
        leaf = self.source[start:stop].replace('paint(edit', 'leaf(edit', 1)
        candidate = self.source[:start]+'''paint(edit lane:Bytes,value:Value,mode:Mode)->Result[Count,Code] {
  return leaf(lane,value,mode);
}
'''+self.source[stop:]+leaf
        self.checked(candidate)
        escaped = self.source.replace('return Ok(Total(left)*100+Total(right));',
                                      'again:=await child; return Ok(Total(left)*100+Total(right));')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(escaped)
        self.assertEqual(caught.exception.code, 'S_SCOPE')
        captured = self.source.replace('input[split..extent]', 'input[split..child]')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(captured)
        self.assertEqual(caught.exception.code, 'S_SCOPE')
