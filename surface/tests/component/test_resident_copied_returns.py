"""Only certified copied returns close retained-view resident scopes early."""
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/resident-copied-returns'
CORE = ROOT/'core/std/vector_transfer.vive'
OLD = ROOT/'surface/tests/stdlib/vector-find'
SCALAR_HELPERS = '''
double(value:Value)->Value { return value+value; }
pub copied_double(view vec:Vector,index:Count)->Value {
  match return_word(vec,index) {
    Err(_) => { return 0; }
    Ok(cell) => { return double(Value(cell.value)); }
  }
}
pub copied_domain(view vec:Vector,index:Count)->Value {
  match return_word(vec,index) {
    Err(_) => { return 0; }
    Ok(cell) => { return Value(cell.value); }
  }
}
pub copied_nonzero(view vec:Vector,index:Count)->Bool {
  match return_word(vec,index) {
    Err(_) => { return false; }
    Ok(cell) => { return Value(cell.value)!=0; }
  }
}
'''
SCALAR_CALLER = '''module resident_scalar_returns;
import std.vector as v;
pub run(item:v.Value)->Result[Bool,v.Empty] {
  match v.init(1) {
    Err(_) => { return Err(0); }
    Ok(vec) => {
      match v.push(vec,item) { Err(_) => { closed:=v.release(vec); return Err(0); } Ok(_) => {} }
      doubled:=v.copied_double(vec,0);
      copied:=v.copied_domain(vec,0);
      nonzero:=v.copied_nonzero(vec,0);
      valid:=doubled==copied+copied && nonzero==(copied!=0);
      closed:=v.release(vec);
      return Ok(valid);
    }
  }
}
'''


class ResidentCopiedReturns(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-resident-return-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    @contextmanager
    def tree(self, treatment, cohort=''):
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            base = PACKET/cohort/treatment
            shutil.copytree(base/'std', root/'std')
            shutil.copy2(base/'application.vive', root/'application.vive')
            yield root

    def core_modes(self, checked, label):
        for mode in ('inline', 'shared'):
            core, mapping = export(checked, 'run', calls=mode)
            self.assertTrue(mapping)
            target = self.directory/(label+'-'+mode+'.vive')
            target.write_text(core)
            self.core_admits(target)

    def test_named_sum_and_scalar_Result_returns_preserve_APIs_and_actual_Core(self):
        for cohort in ('', 'guard'):
            expected = None
            for treatment in ('control', 'candidate'):
                with self.subTest(cohort=cohort, treatment=treatment), self.tree(treatment, cohort) as root:
                    checked = load(root/'application.vive', self.library)
                    if expected is None:
                        expected = checked.api('run')
                    else:
                        self.assertEqual(checked.api('run'), expected)
                    self.core_modes(checked, (cohort or 'main')+'-'+treatment)
        copied = load(PACKET/'control/std/vector.vive', self.library)
        candidate = load(PACKET/'candidate/std/vector.vive', self.library)
        self.assertEqual(candidate.api(), copied.api())
        # The facade grows additively (swap/clear/truncate land after this
        # packet froze), so the historical byte-equality check is now a
        # frozen-API comparison; the additions are pinned in their own slice
        # tests.
        production = load(ROOT/'surface/std/vector.vive', self.library)
        for name in candidate.api()['functions']:
            self.assertEqual(production.api(name), candidate.api(name))
        self.assertEqual(production.observation['providers']['get'],
                         candidate.observation['providers']['get'])
        current = json.loads((PACKET/'CASES.json').read_text())
        prior = json.loads((OLD/'CASES.json').read_text())
        self.assertEqual(current['cases'], prior['cases'])
        self.assertEqual(len(current['cases']), 8)

    def test_bare_domain_Bool_and_nested_pure_scalar_helper_calls_admit_both_Core_modes(self):
        with self.tree('candidate', 'guard') as root:
            vendor = root/'std/vector.vive'
            vendor.write_text(vendor.read_text()+SCALAR_HELPERS)
            checked = load(root/'application.vive', self.library, source=SCALAR_CALLER)
            for name, result in [('copied_double', 'std.vector.Value'),
                                 ('copied_domain', 'std.vector.Value'), ('copied_nonzero', 'Bool')]:
                self.assertEqual(checked.functions['std.vector.'+name]['result'], result)
            # Source calls lower in a fresh function context; later Core inlining
            # must not mistake double's own return for its caller's loan return.
            self.core_modes(checked, 'scalar-helpers')

    def test_record_return_adoption_keeps_nested_outcome_owner_and_edit_fences(self):
        shapes = [
            ('record', 'record ReturnPair { left:Value;right:Value; }\n',
             'ReturnPair', 'ReturnPair(0,0)', 'ReturnPair(saved,0)', 'ReturnPair(Value(cell.value),0)'),
            ('nested', 'sum ReturnInner { Leaf(Value) }\nsum ReturnOuter { Have(ReturnInner), None }\n',
             'ReturnOuter', 'None()', 'Have(Leaf(saved))', 'Have(Leaf(Value(cell.value)))'),
            ('owning', '', 'Result[Vector,Empty]', 'Err(0)', 'Err(0)', 'Err(0)'),
        ]
        with self.tree('control', 'guard') as root:
            vendor = root/'std/vector.vive'
            base = vendor.read_text()
            for label, declarations, result, refusal, outside, inside in shapes:
                control = declarations+f'''shape_query(view vec:Vector,index:Count)->{result} {{
  saved:Value:=0;
  match return_word(vec,index) {{
    Err(_) => {{ return {refusal}; }}
    Ok(cell) => {{ saved=Value(cell.value); }}
  }}
  return {outside};
}}
'''
                candidate = control.replace('saved=Value(cell.value);',
                    'if index==0 { return '+inside+'; } saved=Value(cell.value);', 1)
                with self.subTest(shape=label):
                    if label in ('nested', 'owning'):
                        # These declarations already fail the global module
                        # profile. Do not call them admitted copied controls or
                        # attribute their refusal to the new return checker.
                        vendor.write_text(base)
                        load(root/'application.vive', self.library)
                        code, message = {
                            'nested': ('S_UNSUPPORTED', 'named module outcomes require scalar payloads'),
                            'owning': ('S_RESOURCE', 'owner results require a private acquisition prototype'),
                        }[label]
                        for form in (control, candidate):
                            vendor.write_text(base+form)
                            with self.assertRaises(Diagnostic) as caught:
                                load(root/'application.vive', self.library)
                            self.assertEqual(caught.exception.code, code)
                            self.assertIn(message, caught.exception.message)
                        continue
                    vendor.write_text(base+control)
                    load(root/'application.vive', self.library)
                    vendor.write_text(base+candidate)
                    # S-LOAN-006 adopts only this direct scalar-leaf record row.
                    admitted = load(root/'application.vive', self.library)
                    self.core_modes(admitted, 'adopted-direct-record-return')
            # Identical nominal and guard body, different incoming authority.
            anchor = 'pub guarded_copy(view vec:Vector,index:Count,selected:Bool)'
            self.assertEqual(base.count(anchor), 1)
            vendor.write_text(base.replace(anchor, anchor.replace('(view ', '(edit ')))
            load(root/'application.vive', self.library)
            early = (PACKET/'guard/candidate/std/vector.vive').read_text()
            vendor.write_text(early.replace(anchor, anchor.replace('(view ', '(edit ')))
            with self.assertRaises(Diagnostic) as caught:
                load(root/'application.vive', self.library)
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
            self.assertIn('first resident arm must fall through', caught.exception.message)

    def test_missing_or_mismatched_genuine_return_certificate_cannot_lower(self):
        result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
            'env', 'lean', '--run', PACKET/'RawCertificates.lean', PACKET, CORE],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0,
                         f'actual certificate fixture exit {result.returncode}\n{result.stdout}{result.stderr}')
        self.assertIn('PASS genuine resident returns lower; missing and mismatched certificates refuse', result.stdout)
