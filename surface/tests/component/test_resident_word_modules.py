"""Private module resident roles retain defining-module and typed loan authority."""
from contextlib import contextmanager
from pathlib import Path
import re
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/resident-word-modules'
CORE = ROOT/'core/std/vector_transfer.vive'
COUNT_CLIENT = '''module module_count_client;
import std.vector as v;
size(view vec:v.Vector)->Result[v.Count,v.Refused] {
  for index in 0..v.Count(1) { observed:=v.len(vec); }
  return v.len(vec);
}
pub run(cap:v.Count)->Result[v.Count,v.Refused] {
  match v.init(cap) {
    Err(code) => { return Err(code); }
    Ok(vec) => { result:=size(vec); closed:=v.release(vec); return result; }
  }
}
'''


class ResidentWordModules(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-resident-module-tests-')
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

    def check_files(self, files):
        with self.tree(files) as root:
            return load(root/'source.vive', self.library).api('run')

    def refused(self, files, code, message=None):
        with self.tree(files) as root, self.assertRaises(Diagnostic) as caught:
            load(root/'source.vive', self.library)
        self.assertEqual(caught.exception.code, code)
        if message is not None:
            self.assertIn(message, caught.exception.message)

    def test_public_view_wrapper_and_selected_root_API_admit_both_Core_modes(self):
        expected = self.check_files(self.files('control'))
        for treatment in ('control', 'candidate'):
            with self.subTest(treatment=treatment), self.tree(self.files(treatment)) as root:
                checked = load(root/'source.vive', self.library)
                self.assertEqual(checked.api('run'), expected)
                self.assertEqual(checked.functions['std.vector.snapshot']['parameters'],
                    [['vec', 'std.vector.Vector'], ['index', 'std.vector.Count'], ['cap', 'std.vector.Count']])
                self.assertEqual(checked.functions['std.vector.snapshot']['access'], {'vec': 'view'})
                if treatment == 'candidate':
                    plan = checked.observation['providers']['std.vector.at']
                    self.assertEqual(plan['resident'], {'role': 'std.vector.Cell', 'parentInput': 0,
                                                        'reference': 0, 'output': 2})
                    self.assertNotIn('std.vector.Cell', checked.observation['owner_types'])
                library = load(root/'std/vector.vive', self.library)
                signature = library.api('snapshot')['functions']['snapshot']
                self.assertEqual(signature['parameters'],
                    [['vec', 'std.vector.Vector'], ['index', 'std.vector.Count'], ['cap', 'std.vector.Count']])
                self.assertEqual(signature['result'], {'Result': ['std.vector.Value', 'std.vector.Empty']})
                self.assertEqual(signature['access'], {'vec': 'view'})
                with self.assertRaises(Diagnostic) as caught:
                    export(library, 'snapshot')
                self.assertEqual(caught.exception.code, 'S_ENTRY')
                for mode in ('inline', 'shared'):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertEqual({Path(row['source']).name for row in mapping}, {'source.vive', 'vector.vive'})
                    if treatment == 'candidate':
                        self.assertIn('call vector_get<word> ', core)
                        self.assertIn('ref.word ', core)
                    target = self.directory/(treatment+'-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)

    def test_private_role_producer_names_are_not_compiler_identities(self):
        files = self.files()
        expected = self.check_files(files)
        text = re.sub(r'\bCell\b', 'ResidentWord', files['std/vector.vive'])
        text = re.sub(r'\bat(?=\()', 'borrow_word', text)
        files['std/vector.vive'] = text
        with self.tree(files) as root:
            checked = load(root/'source.vive', self.library)
            self.assertEqual(checked.api('run'), expected)
            self.assertEqual(checked.observation['providers']['std.vector.borrow_word']['resident']['role'],
                             'std.vector.ResidentWord')
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                target = self.directory/('renamed-'+mode+'.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_private_public_foreign_and_invalid_catalog_boundaries_stay_closed(self):
        files = self.files()
        self.check_files(files)
        private_call = dict(files)
        private_call['source.vive'] = files['source.vive'].replace('v.snapshot(vec,index,cap)', 'v.at(vec,index)', 1)
        self.refused(private_call, 'S_VISIBILITY')
        private_type = dict(files)
        private_type['source.vive'] += '\nleak(view item:v.Cell)->v.Value { return 0; }\n'
        self.refused(private_type, 'S_VISIBILITY')
        foreign = dict(files)
        foreign['source.vive'] += '\nforeign(view vec:v.Vector,index:v.Count)->Result[v.Value,v.Empty] = vector_read_word;\n'
        self.refused(foreign, 'S_VISIBILITY', 'only std.vector may bind Core operations')
        for label, before, after, code in [
            ('public-role', 'resource Cell;', 'pub resource Cell;', 'S_OPERATION'),
            ('public-producer', 'at(view vec:', 'pub at(view vec:', 'S_OPERATION'),
            ('wrong-real-producer', '= vector_get[word];', '= vector_read_word;', 'S_LIBRARY'),
        ]:
            candidate = dict(files)
            self.assertEqual(candidate['std/vector.vive'].count(before), 1)
            candidate['std/vector.vive'] = candidate['std/vector.vive'].replace(before, after, 1)
            with self.subTest(fence=label): self.refused(candidate, code)
        pending = dict(files)
        pending['std/vector.vive'] += '\nresource Pending;\n'
        self.refused(pending, 'S_OPERATION', 'private incoming view and duty units cannot be imported')

    def test_unused_resident_roles_do_not_poison_count_clients_but_loans_stay_nonloop(self):
        files = self.files()
        files['source.vive'] = COUNT_CLIENT
        self.check_files(files)
        pending = dict(files)
        pending['std/vector.vive'] += '\nresource Pending;\n'
        self.refused(pending, 'S_OPERATION', 'count iteration excludes pending duties')
        # Ordinary scalar work after the scope is admitted; the same loop inside
        # the active resident arm has no new permission from modular admission.
        files = self.files()
        library = files['std/vector.vive']
        before = '  if saved!=repeated { return Err(0); }'
        self.assertEqual(library.count(before), 1)
        outside = dict(files)
        outside['std/vector.vive'] = library.replace(before,
            '  while false { saved=saved; }\n'+before, 1)
        self.check_files(outside)
        inside = dict(files)
        marker = '      saved=Value(cell.value);'
        self.assertEqual(library.count(marker), 1)
        inside['std/vector.vive'] = library.replace(marker,
            '      while false { saved=saved; }\n'+marker, 1)
        self.refused(inside, 'S_RESOURCE', 'first resident arm must fall through')
