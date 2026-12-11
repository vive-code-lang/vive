"""Count resource views keep the existing custody, profile and typing gates."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/iteration/readonly-count-helpers'
CORE = ROOT/'core/std/vector_transfer.vive'


def depth_source(depth, counted):
    functions = ['chain0(view vec:v.Vector)->v.Count {return 0;}']
    for index in range(1, depth+1):
        functions.append(f'chain{index}(view vec:v.Vector)->v.Count {{return chain{index-1}(vec);}}')
    body = ('for index in 0..limit { observed:=chain'+str(depth)+'(vec); }' if counted else
            'index:v.Count:=0; while index<limit { observed:=chain'+str(depth)+'(vec); index=index+1; }')
    return 'module depth_probe; import std.vector as v;\n'+'\n'.join(functions)+(
        '\npub probe(view vec:v.Vector,limit:v.Count)->v.Count {'+body+' return 0;}\n')


class CountResourceViews(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-count-view-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        (cls.directory/'std').mkdir()
        shutil.copy2(ROOT/'surface/std/vector.vive', cls.directory/'std/vector.vive')
        cls._provider = None
        cls.fences = json.loads((PACKET/'FOCUS-FENCES.json').read_text())['rows']

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    def checked(self, source):
        return load(self.directory/'probe.vive', self.library, source=source)

    def test_while_count_APIs_zero_refusal_entries_and_both_Core_modes(self):
        control = self.checked((PACKET/'focus-prefix-while.vive').read_text())
        candidate = self.checked((PACKET/'focus-prefix-count.vive').read_text())
        self.assertEqual(candidate.api(), control.api())
        fn = candidate.api('prefix')['functions']['prefix']
        self.assertEqual(fn['parameters'], [['vec', 'std.vector.Vector'],
                                          ['key', 'std.vector.Value'], ['limit', 'std.vector.Count']])
        self.assertEqual(fn['access'], {'vec': 'view'})
        self.assertEqual(fn['result'], 'std.vector.Search')
        with self.assertRaises(Diagnostic) as caught:
            export(candidate, 'prefix')
        self.assertEqual(caught.exception.code, 'S_ENTRY')
        # These complete entries choose a zero endpoint or a genuine get Err.
        # Their independent runtime outcomes belong to the ten-history packet.
        for actor, checked in [('while', control), ('count', candidate)]:
            for entry in ('run', 'zero', 'refused'):
                for mode in ('inline', 'shared'):
                    core, mapping = export(checked, entry, calls=mode)
                    self.assertTrue(mapping)
                    path = self.directory/(actor+'-'+entry+'-'+mode+'.vive')
                    path.write_text(core)
                    self.core_admits(path)

    def test_index_nominal_and_immutability_remain_checked(self):
        for row in self.fences:
            if row['id'] not in ('immutable-index', 'exact-index-nominal'): continue
            self.checked(row['control'])
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                self.checked(row['candidate'])
            self.assertEqual(caught.exception.code, row['expected_code'])

    def test_readonly_formals_cannot_be_edited_or_consumed(self):
        for row in self.fences:
            if row['id'] in ('immutable-index', 'exact-index-nominal'): continue
            self.checked(row['control'])
            with self.subTest(case=row['id']):
                if row['id'] in {'active-loop-acquisition', 'two-resource-formals'}:
                    self.checked(row['candidate'])
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(row['candidate'])
                if row['id'] == 'failure-scope':
                    # Keep discards a distinct finalizer error. The ordinary return
                    # still has to consume extra. Replace must match the error type.
                    self.assertEqual(caught.exception.code, 'S_RESOURCE')
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(row['candidate'].replace("using keep", "using replace"))
                self.assertEqual(caught.exception.code, row['expected_code'])
                if 'message_contains' in row:
                    self.assertIn(row['message_contains'], caught.exception.message)

    def test_deep_counted_view_and_edit_helpers(self):
        self.checked(depth_source(11, True))
        base = next(row['control'] for row in self.fences if row['id'] == 'view-to-edit')
        edit_control = base.replace('probe(view vec:', 'probe(edit vec:').replace(
            '  index:v.Count := 0;\n  while index<v.Count(1) {',
            '  for index in 0..v.Count(1) {').replace('    index=index+1;\n', '')
        self.checked(edit_control)


if __name__ == '__main__':
    unittest.main()
