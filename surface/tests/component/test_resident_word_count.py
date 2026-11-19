"""Outer count residents reuse checked scope closure without changing count semantics."""
from contextlib import contextmanager
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/resident-word-count'
WHILE = ROOT/'surface/tests/resources/resident-word-loops'
CORE = ROOT/'core/std/vector_transfer.vive'


class ResidentWordCount(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-count-resident-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    def files(self, treatment='candidate'):
        return {name: (PACKET/treatment/name).read_text()
                for name in ('source.vive', 'std/vector.vive')}

    @contextmanager
    def tree(self, files):
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            for name, text in files.items():
                path = root/name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            yield root

    def checked(self, files):
        with self.tree(files) as root:
            return load(root/'source.vive', self.library).api('run')

    def refused(self, files, code, message):
        with self.tree(files) as root, self.assertRaises(Diagnostic) as caught:
            load(root/'source.vive', self.library)
        self.assertEqual(caught.exception.code, code)
        self.assertIn(message, caught.exception.message)

    def scan_edit(self, files, transform):
        result = dict(files)
        text = result['std/vector.vive']
        start = text.rindex('\npub scan(')
        result['std/vector.vive'] = text[:start]+transform(text[start:])
        return result

    def core_modes(self, files, label):
        with self.tree(files) as root:
            checked = load(root/'source.vive', self.library)
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                target = self.directory/(label+'-'+mode+'.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_count_pair_preserves_API_while_actor_bytes_and_actual_Core(self):
        expected = self.checked(self.files('control'))
        self.assertEqual(self.checked(self.files()), expected)
        for treatment in ('control', 'candidate'):
            self.assertEqual((PACKET/treatment/'source.vive').read_bytes(),
                             (WHILE/treatment/'source.vive').read_bytes())
            self.core_modes(self.files(treatment), treatment)
        # This packet reuses prior manual histories; it does not regenerate them.
        current = json.loads((PACKET/'CASES.json').read_text())
        prior = json.loads((WHILE/'CASES.json').read_text())
        self.assertEqual(current['cases'], prior['cases'])
        self.assertEqual(len(current['cases']), 8)

    def test_cursor_is_immutable_and_mutable_endpoint_is_snapshotted_before_loop(self):
        files = self.files()
        self.checked(files)
        reassigned = self.scan_edit(files, lambda s: s.replace(
            '  for index in 0..limit {', '  for index in 0..limit {\n    index=index;', 1))
        self.refused(reassigned, 'S_CONTROL', 'count iteration indices cannot be assigned')
        mutated = self.scan_edit(files, lambda s: s.replace(
            '  for index in 0..limit {', '  for index in 0..limit {\n    limit=Count(0);', 1))
        text = mutated['std/vector.vive']
        lines = text.splitlines()
        header_line = next(i+1 for i, line in enumerate(lines) if line == '  for index in 0..limit {')
        write_line = header_line+1
        with self.tree(mutated) as root:
            checked = load(root/'source.vive', self.library)
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                instructions = core.splitlines()
                header = [(row['core_line'], instructions[row['core_line']-1].strip().split())
                          for row in mapping if Path(row['source']).name == 'vector.vive' and row['line'] == header_line]
                compare, = [(position, words) for position, words in header if words[:1] == ['lt']]
                bound = compare[1][2]
                snapshots = [(position, words) for position, words in header if words[:2] == ['set', bound]]
                self.assertEqual(len(snapshots), 1)
                self.assertLess(snapshots[0][0], compare[0])
                writes = [instructions[row['core_line']-1].strip().split() for row in mapping
                          if Path(row['source']).name == 'vector.vive' and row['line'] == write_line]
                destinations = {words[1] for words in writes if words[:1] == ['set']}
                self.assertTrue(destinations)
                self.assertNotIn(bound, destinations)
                target = self.directory/('snapshot-'+mode+'.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_nested_bodies_and_direct_header_producers_stay_closed(self):
        def nested(s, call, loop):
            begin = s.index('    match '+call+'(vec,index) {')
            # This is the count body's final close followed by the result return.
            end = s.index('  }\n  return Ok(total);', begin)
            body = s[begin:end]
            return s[:begin]+'    '+loop+' {\n'+body+'    }\n'+s[end:]
        for loop in ('while false', 'for inner in 0..Count(1)'):
            with self.subTest(loop=loop):
                copied = self.scan_edit(self.files('control'), lambda s: nested(s, 'get', loop))
                resident = self.scan_edit(self.files(), lambda s: nested(s, 'at', loop))
                self.checked(copied)
                self.refused(resident, 'S_RESOURCE', 'resident matches require one non-loop lexical arm')
        control = self.scan_edit(self.files('control'), lambda s: s.replace('0..limit', '0..Count(1)', 1))
        self.checked(control)
        header = self.scan_edit(self.files('control'), lambda s: s.replace('0..limit', '0..Count(at(vec,0))', 1))
        self.refused(header, 'S_TYPE', 'numeric operation requires a numeric domain')

    def test_exact_view_formal_and_live_arm_rules_do_not_follow_from_count_syntax(self):
        self.checked(self.files())
        self.checked(self.scan_edit(self.files('control'), lambda s: s.replace('scan(view vec:', 'scan(edit vec:', 1)))
        self.refused(self.scan_edit(self.files(), lambda s: s.replace('scan(view vec:', 'scan(edit vec:', 1)),
                     'S_RESOURCE', 'loop residents require the exact explicit retained view formal')
        marker = '        total=total+Value(cell.value);'
        returned = self.scan_edit(self.files(), lambda s: s.replace(marker,
            'if cap==4 { return Err(total); }\n'+marker, 1))
        self.core_modes(returned, 'adopted-retained-view-count-return')
        for statement in ('if cap==4 { break; }',
                          'if cap==4 { continue; }', 'while false { total=total; }'):
            with self.subTest(statement=statement):
                candidate = self.scan_edit(self.files(), lambda s: s.replace(marker, statement+'\n'+marker, 1))
                self.refused(candidate, 'S_RESOURCE', 'first resident arm must fall through')
        # The existing lexical count profile still requires an authored type;
        # resolved private inference never fills the source AST for this gate.
        def inferred(s):
            return s.replace('pub scan(view vec:Vector,', 'scan_impl(view vec,', 1)+'''
pub scan(view vec:Vector,limit:Count,cap:Count)->Result[Value,Value] {
  return scan_impl(vec,limit,cap);
}
'''
        for treatment in ('control', 'candidate'):
            self.refused(self.scan_edit(self.files(treatment), inferred), 'S_RESOURCE',
                         'count loops require an ordinary retained edit or view helper')
