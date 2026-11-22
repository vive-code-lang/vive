"""Direct scalar-leaf record returns retain exact resident parent authority."""
from contextlib import contextmanager
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/resident-record-returns'
CORE = ROOT/'core/std/vector_transfer.vive'


class ResidentRecordReturns(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-resident-record-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    @contextmanager
    def tree(self, treatment):
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            shutil.copytree(PACKET/treatment/'std', root/'std')
            shutil.copy2(PACKET/treatment/'application.vive', root/'application.vive')
            yield root

    def refusal(self, root, source, code, message):
        (root/'std/vector.vive').write_text(source)
        with self.assertRaises(Diagnostic) as caught:
            load(root/'application.vive', self.library)
        self.assertEqual(caught.exception.code, code)
        self.assertIn(message, caught.exception.message)

    def core_modes(self, checked, label):
        for mode in ('inline', 'shared'):
            core, mapping = export(checked, 'run', calls=mode)
            self.assertTrue(mapping)
            target = self.directory/(label+'-'+mode+'.vive')
            target.write_text(core)
            self.core_admits(target)

    def test_direct_flat_nested_records_keep_exact_APIs_and_actual_Core(self):
        expected = None
        for treatment in ('control', 'candidate'):
            module = load(PACKET/treatment/'std/vector.vive', self.library)
            api = module.api('envelope_copy')
            self.assertEqual(api['records'], {
                'std.vector.ReadPair': [['narrow', 'std.vector.RecordSmall'], ['full', 'std.vector.Value']],
                'std.vector.ReadEnvelope': [['pair', 'std.vector.ReadPair'], ['mirror', 'std.vector.Value'], ['selected', 'Bool']],
            })
            for name, result in [('pair_copy', 'std.vector.ReadPair'),
                                 ('envelope_copy', 'std.vector.ReadEnvelope')]:
                fn = module.api(name)['functions'][name]
                self.assertEqual(fn['result'], result)
                self.assertEqual(fn['access'], {'vec': 'view'})
                self.assertTrue(fn['surface_only'])
                with self.assertRaises(Diagnostic) as caught:
                    export(module, name)
                self.assertEqual(caught.exception.code, 'S_ENTRY')
            with self.tree(treatment) as root:
                checked = load(root/'application.vive', self.library)
                if expected is None: expected = checked.api('run')
                else: self.assertEqual(checked.api('run'), expected)
                self.core_modes(checked, treatment)
        copied = load(PACKET/'control/std/vector.vive', self.library)
        candidate = load(PACKET/'candidate/std/vector.vive', self.library)
        self.assertEqual(candidate.api(), copied.api())
        self.assertEqual(candidate.observation['providers']['get'], copied.observation['providers']['get'])

    def test_result_record_payload_can_be_copied_before_arm_exit(self):
        control = '''
record_result(view vec:Vector,index:Count,selected:Bool)->Result[ReadPair,Empty] {
  saved:Value:=0;
  match record_word(vec,index) {
    Err(code) => { return Err(code); }
    Ok(cell) => { saved=Value(cell.value); }
  }
  return Ok(ReadPair(0,saved));
}
'''
        inside = control.replace('saved=Value(cell.value);',
            'if selected { return Ok(ReadPair(0,Value(cell.value))); } saved=Value(cell.value);', 1)
        with self.tree('control') as root:
            vendor = root/'std/vector.vive'
            base = vendor.read_text()
            vendor.write_text(base+control)
            load(root/'application.vive', self.library)
            vendor.write_text(base+inside)
            load(root/'application.vive', self.library)

    def test_retained_edit_parent_survives_but_a_local_owner_must_be_closed(self):
        with self.tree('control') as root:
            vendor = root/'std/vector.vive'
            base = vendor.read_text()
            anchor = 'pub pair_copy(view vec:Vector,index:Count,selected:Bool)'
            self.assertEqual(base.count(anchor), 1)
            vendor.write_text(base.replace(anchor, anchor.replace('(view ', '(edit ')))
            load(root/'application.vive', self.library)
            early = (PACKET/'candidate/std/vector.vive').read_text()
            vendor.write_text(early.replace(anchor, anchor.replace('(view ', '(edit ')))
            load(root/'application.vive', self.library)
            control = '''
local_pair(item:Value)->ReadPair {
  match init(1) {
    Err(_) => { return ReadPair(0,0); }
    Ok(vec) => {
      match push(vec,item) { Err(_) => { closed:=release(vec); return ReadPair(0,0); } Ok(_) => {} }
      saved:Value:=0;
      match record_word(vec,0) {
        Err(_) => { closed:=release(vec); return ReadPair(0,0); }
        Ok(cell) => { saved=Value(cell.value); }
      }
      closed:=release(vec);
      return ReadPair(0,saved);
    }
  }
}
'''
            vendor.write_text(base+control)
            load(root/'application.vive', self.library)
            early = control.replace('saved=Value(cell.value);',
                'if item==7 { return ReadPair(0,Value(cell.value)); } saved=Value(cell.value);', 1)
            self.refusal(root, base+early, 'S_RESOURCE', 'ordinary return must consume')

    def test_resident_projection_can_supply_a_copyable_record_helper(self):
        control = '''
echo_pair(value:ReadPair)->ReadPair { return value; }
relay_pair(view vec:Vector,index:Count,selected:Bool)->ReadPair {
  saved:Value:=0;
  match record_word(vec,index) {
    Err(_) => { return ReadPair(0,0); }
    Ok(cell) => { saved=Value(cell.value); }
  }
  return echo_pair(ReadPair(0,saved));
}
'''
        early = control.replace('saved=Value(cell.value);',
            'if selected { return echo_pair(ReadPair(0,Value(cell.value))); } saved=Value(cell.value);', 1)
        with self.tree('control') as root:
            vendor = root/'std/vector.vive'
            base = vendor.read_text()
            vendor.write_text(base+control)
            load(root/'application.vive', self.library)
            vendor.write_text(base+early)
            load(root/'application.vive', self.library)
