"""Outer readonly while iterations close each resident before the backedge."""
from contextlib import contextmanager
from pathlib import Path
import re
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/resident-word-loops'
CORE = ROOT/'core/std/vector_transfer.vive'


class ResidentWordLoops(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-loop-resident-tests-')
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

    def refused(self, files, message, code='S_RESOURCE'):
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

    def test_prefix_Result_API_and_both_actual_Core_modes(self):
        copied = self.checked(self.files('control'))
        self.assertEqual(self.checked(self.files()), copied)
        with self.tree(self.files()) as root:
            checked = load(root/'source.vive', self.library)
            scan = checked.functions['std.vector.scan']
            self.assertEqual(scan['parameters'], [['vec', 'std.vector.Vector'],
                                                  ['limit', 'std.vector.Count'], ['cap', 'std.vector.Count']])
            self.assertEqual(scan['access'], {'vec': 'view'})
            self.assertEqual(scan['result'], {'Result': ['std.vector.Value', 'std.vector.Value']})
        for treatment in ('control', 'candidate'):
            self.core_modes(self.files(treatment), treatment)

    def test_outer_context_resumes_but_nested_and_header_sites_stay_closed(self):
        candidate = self.files()
        # Completing a nested scalar loop restores the immutable outer Walk.
        after_nested = self.scan_edit(candidate, lambda s: s.replace(
            '    match at(vec,index) {', '    while false { index=index; }\n    match at(vec,index) {', 1))
        self.core_modes(after_nested, 'after-nested')
        for call in ('get', 'at'):
            treatment = 'control' if call == 'get' else 'candidate'
            def nested(s):
                begin = s.index('    match '+call+'(vec,index) {')
                end = s.index('    index=index+1;', begin)
                body = s[begin:end]
                return s[:begin]+'    while true {\n'+body+'      break;\n    }\n'+s[end:]
            files = self.scan_edit(self.files(treatment), nested)
            if call == 'get': self.checked(files)
            else: self.refused(files, 'resident matches require one non-loop lexical arm')
        def counted(s):
            return s.replace('  while index<limit {', '  for index in 0..limit {', 1).replace(
                '    index=index+1;\n', '', 1)
        self.checked(self.scan_edit(self.files('control'), counted))
        # S-LOAN-004 intentionally admits this exact former count refusal.
        self.core_modes(self.scan_edit(candidate, counted), 'adopted-outer-count')
        header = self.scan_edit(self.files('control'), lambda s: s.replace(
            'while index<limit', 'while index<Count(1)', 1))
        self.checked(header)
        bad_header = self.scan_edit(self.files('control'), lambda s: s.replace(
            'while index<limit', 'while index<Count(at(vec,index))', 1))
        # This malformed numeric header is rejected by the existing type gate;
        # a resident producer is never an ordinary condition expression.
        self.refused(bad_header, 'numeric operation requires a numeric domain', code='S_TYPE')

    def test_explicit_readonly_origin_not_same_nominal_edit_or_inferred_AST(self):
        self.checked(self.files())
        renamed = self.scan_edit(self.files(), lambda s: re.sub(r'\bvec\b', 'incoming', s))
        self.core_modes(renamed, 'renamed-view')
        self.checked(self.scan_edit(self.files('control'), lambda s: s.replace('scan(view vec:', 'scan(edit vec:', 1)))
        self.refused(self.scan_edit(self.files(), lambda s: s.replace('scan(view vec:', 'scan(edit vec:', 1)),
                     'loop residents require the exact explicit retained view formal')
        def inferred(s):
            s = s.replace('pub scan(view vec:Vector,', 'scan_impl(view vec,', 1)
            return s+'''\npub scan(view vec:Vector,limit:Count,cap:Count)->Result[Value,Value] {
  return scan_impl(vec,limit,cap);
}
'''
        self.checked(self.scan_edit(self.files('control'), inferred))
        self.refused(self.scan_edit(self.files(), inferred),
                     'loop residents require the exact explicit retained view formal')
        local = '''
pub local_scan(cap:Count,item:Value,limit:Count)->Result[Value,Value] {
  match init(cap) {
    Err(_) => { return Err(0); }
    Ok(vec) => {
      total:Value:=0;
      index:Count:=0;
      while index<limit {
        match CALL(vec,index) {
          Ok(PAYLOAD) => { total=total+READ; }
          Err(_) => { closed:=release(vec); return Err(total); }
        }
        index=index+1;
      }
      closed:=release(vec);
      return Ok(total);
    }
  }
}
'''
        # Same ordinary Source nominal, but this duty originates at init's
        # payload binding rather than an incoming readonly formal.
        for call, payload, read in [('get', 'value', 'value'), ('at', 'cell', 'Value(cell.value)')]:
            files = self.files()
            files['std/vector.vive'] += local.replace('CALL', call).replace('PAYLOAD', payload).replace('READ', read)
            if call == 'get': self.checked(files)
            else: self.refused(files, 'loop residents require the exact explicit retained view formal')

    def test_live_arm_transfers_and_propagation_remain_refused(self):
        self.checked(self.files())
        marker = '        total=total+Value(cell.value);'
        returned = self.scan_edit(self.files(), lambda s: s.replace(marker,
            'if cap==4 { return Err(total); }\n'+marker, 1))
        self.core_modes(returned, 'adopted-retained-view-return')
        for statement in ('if cap==4 { break; }',
                          'if cap==4 { continue; }', 'while false { total=total; }'):
            with self.subTest(statement=statement):
                files = self.scan_edit(self.files(), lambda s: s.replace(marker, statement+'\n'+marker, 1))
                self.refused(files, 'first resident arm must fall through')
        helper = '\nmaybe(value:Value)->Result[Value,Value] { return Ok(value); }\n'
        control = self.scan_edit(self.files(), lambda s: helper+s.replace(
            '    index=index+1;', '    after:=maybe(total)?;\n    index=index+1;', 1))
        self.checked(control)
        candidate = self.scan_edit(self.files(), lambda s: helper+s.replace(marker,
            marker+'\n        inside:=maybe(total)?;', 1))
        self.refused(candidate, 'propagation cannot exit an active lexical resident arm')
