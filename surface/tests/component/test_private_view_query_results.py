"""Private readonly resource type holes retain explicit scalar/flat-sum results."""
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/inference/private-resource-view-results'
CORE = ROOT/'core/std/vector_transfer.vive'


class PrivateViewQueryResults(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-private-query-results-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        shutil.copytree(PACKET/'std', cls.directory/'std')
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    def checked(self, source):
        return load(self.directory/'probe.vive', self.library, source=source)

    def fixture(self, shape, treatment):
        return (PACKET/(shape+'-'+treatment+'.vive')).read_text()

    def test_explicit_scalar_Bool_and_named_results_keep_exact_private_nominal(self):
        rows = [('scalar', 'size', 'std.vector.Count'), ('bool', 'is_empty', 'Bool'),
                ('named', 'lookup', 'std.vector.Search')]
        for shape, helper, result in rows:
            with self.subTest(shape=shape):
                explicit = self.checked(self.fixture(shape, 'control'))
                inferred = self.checked(self.fixture(shape, 'candidate'))
                self.assertEqual(explicit.api(), inferred.api())
                fn = inferred.functions[helper]
                parameters = [['vec', 'std.vector.Vector']]
                if shape == 'named': parameters.append(['key', 'std.vector.Value'])
                self.assertEqual(fn['parameters'], parameters)
                self.assertEqual(fn['access'], {'vec': 'view'})
                self.assertEqual(fn['result'], result)
                with self.assertRaises(Diagnostic) as caught:
                    export(inferred, helper)
                self.assertEqual(caught.exception.code, 'S_ENTRY')
                for treatment, checked in [('control', explicit), ('candidate', inferred)]:
                    for mode in ('inline', 'shared'):
                        core, mapping = export(checked, 'run', calls=mode)
                        self.assertTrue(mapping)
                        target = self.directory/(shape+'-'+treatment+'-'+mode+'.vive')
                        target.write_text(core)
                        self.core_admits(target)

    def test_records_and_record_payloads_do_not_receive_flat_sum_inference(self):
        template = '''module query_shape;
import std.vector as v;
DECLARATIONS
query(view vec:v.Vector)->OUTPUT {
  observed:=v.len(vec);
  return VALUE;
}
pub run(cap:v.Count)->v.Count {
  match v.init(cap) {
    Err(_) => { return v.Count(0); }
    Ok(vec) => { result:=query(vec); closed:=v.release(vec); return v.Count(0); }
  }
}
'''
        rows = [
            ('record', 'record Summary { length:v.Count; }', 'Summary', 'Summary(0)'),
            ('record-payload', 'record Summary { length:v.Count; }\nsum Detail { Have(Summary), Missing }',
             'Detail', 'Have(Summary(0))'),
        ]
        for label, declarations, result, value in rows:
            with self.subTest(shape=label):
                control = template.replace('DECLARATIONS', declarations).replace('OUTPUT', result).replace('VALUE', value)
                self.checked(control)
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(control.replace('view vec:v.Vector', 'view vec', 1))
                self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_public_and_mode_holes_and_count_source_gate_stay_closed(self):
        base = self.fixture('scalar', 'candidate')
        self.checked(base)
        rows = [
            ('public', base.replace('size(view vec)', 'pub size(view vec)', 1), 'S_SIGNATURE'),
            ('value', base.replace('size(view vec)', 'size(vec)', 1), 'S_RESOURCE'),
            ('edit', base.replace('size(view vec)', 'size(edit vec)', 1), 'S_RESOURCE'),
        ]
        for label, candidate, code in rows:
            with self.subTest(gate=label), self.assertRaises(Diagnostic) as caught:
                self.checked(candidate)
            self.assertEqual(caught.exception.code, code)
        prefix = 'for index in 0..v.Count(1) { observed:=v.len(vec); }'
        control = self.fixture('scalar', 'control').replace(
            'size(view vec:v.Vector)->v.Count {', 'size(view vec:v.Vector)->v.Count {\n  '+prefix, 1)
        candidate = base.replace('size(view vec)->v.Count {', 'size(view vec)->v.Count {\n  '+prefix, 1)
        self.checked(control)
        with self.assertRaises(Diagnostic) as caught:
            self.checked(candidate)
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('count loops require an ordinary retained edit or view helper', caught.exception.message)

    def test_inferred_readonly_formal_cannot_forward_edit_or_take(self):
        for shape in ('scalar', 'bool', 'named'):
            base = self.fixture(shape, 'candidate')
            self.checked(base)
            header = {'scalar': 'size(view vec)->v.Count {',
                      'bool': 'is_empty(view vec)->Bool {',
                      'named': 'lookup(view vec,key:v.Value)->v.Search {'}[shape]
            for operation in ('ignored:=v.push(vec,v.Value(0));', 'ignored:=v.release(vec);'):
                candidate = base.replace(header, header+'\n  '+operation, 1)
                with self.subTest(shape=shape, operation=operation), self.assertRaises(Diagnostic) as caught:
                    self.checked(candidate)
                self.assertEqual(caught.exception.code, 'S_RESOURCE')
