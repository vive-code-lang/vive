"""Private result cells share exact nominal contracts before ordinary checking."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load, parse

PACKET = Path(__file__).resolve().parents[1] / 'inference/private-scalar-returns'


class PrivateScalarReturns(unittest.TestCase):
    def test_grounded_signatures_orders_and_exports(self):
        cases = json.loads((PACKET / 'CASES.json').read_text())
        apis = json.loads((PACKET / 'API-SELECTION.json').read_text())['entries']
        for file in cases['treatments'].values():
            with self.subTest(file=file):
                checked = load(PACKET / file)
                for name, expected in cases['post_permission_private_types'].items():
                    fn = checked.functions[name]
                    self.assertEqual([p[1] for p in fn['parameters']], expected['parameters'])
                    self.assertEqual(fn['result'], expected['result'])
                for entry, api in apis.items():
                    fingerprint = hashlib.sha256(json.dumps(api, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
                    self.assertEqual(checked.api(entry), dict(api, fingerprint=fingerprint))
                    for mode in ('inline', 'shared'):
                        core, mappings = export(checked, entry, calls=mode)
                        self.assertTrue(core)
                        self.assertTrue(mappings)

    def test_valid_controls_precede_omission_and_nominal_refusals(self):
        fences = json.loads((PACKET / 'FENCES.json').read_text())
        adoption = json.loads((PACKET / 'ADOPTION.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            for row in [*fences['rows'], fences['retained_local_lexical_fence']['frozen_row']]:
                with self.subTest(case=row['id']):
                    path = Path(directory) / (row['id'] + '.vive')
                    control = load(path, source=row['control'])
                    if row['id'] == 'record-result-stays-explicit':
                        # The original scalar-only profile refused this closed constructor.
                        inferred = load(path, source=row['candidate'])
                        self.assertEqual(inferred.functions['make']['result'], 'Pair')
                        self.assertEqual(export(inferred, 'run')[0], export(control, 'run')[0])
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, source=row['candidate'])
                    expected = adoption['corrected_expected'] if row['id'] == adoption['original_fence'] else row['expected_code']
                    self.assertEqual(caught.exception.code, expected)
                    if row['id'] == adoption['original_fence']:
                        old, new = adoption['additional_recursive_actor_edit']
                        load(path, source=row['candidate'].replace(old, new, 1))

    def test_discovered_helper_result_supplies_a_ground_match_anchor(self):
        source = """module ground_helper; pub domain N=0..9; domain Code=0..0;
        leaf() { return N(3); }
        probe(n:N)->Result[N,Code] { return Ok(n); }
        pub run(n:N)->N {
          picked := match probe(n) { Ok(_) => leaf(); Err(_) => 4; };
          return picked;
        }
        """
        with tempfile.TemporaryDirectory() as directory:
            checked = load(Path(directory) / 'anchor.vive', source=source)
            self.assertEqual(checked.functions['leaf']['result'], 'N')
            for mode in ('inline', 'shared'):
                self.assertTrue(export(checked, 'run', calls=mode)[0])

    def test_body_edit_changes_exact_private_result_without_public_API_drift(self):
        source = (PACKET / 'cache-candidate.vive').read_text()
        states = json.loads((PACKET / 'CACHE.json').read_text())
        edit = states['exact_body_edit']
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'cache.vive'
            apis = []
            for state in states['same_cache_steps']:
                text = source if state['body'] == 'original' else source.replace(edit['replace_exact'], edit['with'])
                checked = load(path, source=text)
                self.assertEqual(checked.functions['cache_leaf']['result'], state['expected_private_result'])
                apis.append(checked.api('run'))
            self.assertEqual(apis[0], apis[1])
            self.assertEqual(apis[1], apis[2])

    def test_omitted_results_require_types_on_edit_and_take_parameters(self):
        for mode in ('edit', 'take'):
            with self.subTest(mode=mode), self.assertRaises(Diagnostic) as caught:
                parse(f'module explicit_modes; helper({mode} input) => true;')
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
            self.assertEqual(caught.exception.token.text, 'input')
            self.assertIn('type of input', caught.exception.message)

    def test_omitted_result_does_not_infer_a_default_or_skip_a_bad_branch(self):
        prefix = 'module boundaries; pub domain N=0..9; domain Other=0..9; '
        for body, code in [
            ('unused() { return 3; } pub run(x:N)->N { return x; }', 'S_INFERENCE'),
            ('bad(x:N) { if x==0 { return x; } return Other(3); } pub run(x:N)->N { return bad(x); }', 'S_TYPE'),
            ('bad(x:N) { if x==0 { return x; } } pub run(x:N)->N { return bad(x); }', 'S_RETURN'),
            ('bad(x:Bool) { return x; } pub run(x:N)->N { return bad(true); }', 'S_TYPE'),
        ]:
            with self.subTest(body=body), tempfile.TemporaryDirectory() as directory:
                with self.assertRaises(Diagnostic) as caught:
                    load(Path(directory) / 'bounds.vive', source=prefix + body)
                self.assertEqual(caught.exception.code, code)


if __name__ == '__main__':
    unittest.main()
