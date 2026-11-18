"""Private explicit views infer exact resource types without inferring modes."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/inference/private-resource-views'
CORE = ROOT/'core/std/vector_transfer.vive'


class PrivateResourceViewInference(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-private-resource-view-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        shutil.copytree(PACKET/'std', cls.directory/'std')
        shutil.copyfile(PACKET/'other.vive', cls.directory/'other.vive')
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    def checked(self, source):
        return load(self.directory/'probe.vive', self.library, source=source)

    def fixture(self, name):
        return (PACKET/name).read_text()

    def test_explicit_and_inferred_exact_private_contracts_public_api_and_Core(self):
        explicit = self.checked(self.fixture('control-explicit.vive'))
        inferred = self.checked(self.fixture('candidate-view-hole.vive'))
        self.assertEqual(explicit.api(), inferred.api())
        self.assertEqual(inferred.functions['peek']['parameters'], [['x', 'std.vector.Vector']])
        self.assertEqual(inferred.functions['peek']['access'], {'x': 'view'})
        self.assertEqual(inferred.functions['peek']['result'], {'Result': ['std.vector.Count', 'std.vector.Refused']})
        with self.assertRaises(Diagnostic) as caught:
            export(inferred, 'peek')
        self.assertEqual(caught.exception.code, 'S_ENTRY')
        for label, checked in [('explicit', explicit), ('inferred', inferred)]:
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                path = self.directory/(label+'-'+mode+'.vive')
                path.write_text(core)
                self.core_admits(path)

    def test_conflicting_nominal_unresolved_scalar_and_mode_holes_refuse(self):
        rows = [('conflicting-nominal.vive', 'S_TYPE'),
                ('unused-unresolved.vive', 'S_INFERENCE'),
                ('scalar-cannot-satisfy-view.vive', 'S_RESOURCE'),
                ('default-mode-stays-refused.vive', 'S_RESOURCE'),
                ('edit-hole-stays-refused.vive', 'S_RESOURCE'),
                ('public-hole-stays-refused.vive', 'S_SIGNATURE')]
        for name, code in rows:
            with self.subTest(source=name), self.assertRaises(Diagnostic) as caught:
                self.checked(self.fixture(name).replace(
                    'Err(code) => { return Err(code); }',
                    'Err(_) => { return Err(v.Refused(0)); }')
                    if name == 'conflicting-nominal.vive' else self.fixture(name))
            self.assertEqual(caught.exception.code, code)
            self.assertGreater(caught.exception.token.line, 0)

    def test_readonly_cannot_forward_edit_or_take_and_return_stays_explicit(self):
        base = self.fixture('candidate-view-hole.vive')
        for body in ['closed:=v.release(x); return v.len(x);', 'pushed:=v.push(x,0); return v.len(x);']:
            candidate = base.replace('return v.len(x);', body)
            with self.subTest(body=body), self.assertRaises(Diagnostic) as caught:
                self.checked(candidate)
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
        candidate = base.replace('peek(view x)->Result[v.Count,v.Refused]', 'peek(view x)')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(candidate)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
        self.assertIn('explicit return contract is required', caught.exception.message)

    def test_scalar_input_inference_still_composes_with_explicit_view_mode(self):
        base = self.fixture('candidate-view-hole.vive')
        source = base.replace('peek(view x)', 'peek(view x,index)').replace(
            'return v.len(x);', 'return v.get(x,index);').replace(
            'Result[v.Count,v.Refused] { return v.get',
            'Result[v.Value,v.Empty] { return v.get').replace(
            'result:=peek(vec);', 'result:=peek(vec,v.Count(0));').replace(
            'pub run(cap:v.Count)->Result[v.Count,v.Refused]',
            'pub run(cap:v.Count)->Result[v.Value,v.Empty]').replace(
            'Err(code) => { return Err(code); }', 'Err(_) => { return Err(v.Empty(0)); }')
        checked = self.checked(source)
        self.assertEqual(checked.functions['peek']['parameters'],
                         [['x', 'std.vector.Vector'], ['index', 'std.vector.Count']])
        self.assertEqual(checked.functions['peek']['access'], {'x': 'view'})

    def test_count_permission_does_not_follow_from_inferred_type(self):
        body = 'for index in 0..v.Count(1) { observed:=v.len(x); } return v.len(x);'
        self.checked(self.fixture('control-explicit.vive').replace('return v.len(x);', body))
        with self.assertRaises(Diagnostic) as caught:
            self.checked(self.fixture('candidate-view-hole.vive').replace('return v.len(x);', body))
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('count loops require an ordinary retained edit or view helper', caught.exception.message)
