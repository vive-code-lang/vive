"""Exact local helper type propagation; actual Core admission, no model oracle."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/inference/private-call-graph'


class PrivateCallGraph(unittest.TestCase):
    def check(self, path):
        return subprocess.run([ROOT/'core/.lake/build/bin/vive', 'check', path],
                              text=True, capture_output=True, timeout=120)

    def test_generic_helper_reports_the_untyped_place(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'echo.vive'
            path.write_text('private fn echo<T>(x:T) -> payload = x\n')
            result = self.check(path)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("missing type for 'payload'", result.stderr)

    def test_take_requires_a_type_even_if_an_earlier_word_can_be_inferred(self):
        result = self.check(PACKET / 'refused/custody-type-hole.vive')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('custody parameter', result.stderr)

    def test_omitted_default_supplies_no_type_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'limit.vive'
            text = """private fn limit(x:word floor:word=0 ceiling:word=8)
  guard floor <= x
  guard x <= ceiling
private fn relay(x)
  limit(x)?
"""
            path.write_text(text)
            accepted = self.check(path)
            self.assertEqual(accepted.returncode, 0, accepted.stderr)
            inferred = text.replace('ceiling:word', 'ceiling')
            path.write_text(inferred)
            refused = self.check(path)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn('unresolved private type hole', refused.stderr)
            path.write_text(inferred + """pub signature Pair(x bound:word)
signature Inputs(..limits:Pair)
private fn supply: Inputs
  limit(limits.x, ceiling:limits.bound)?
""")
            grounded = self.check(path)
            self.assertEqual(grounded.returncode, 0, grounded.stderr)

    def test_flow_typed_results_keep_their_own_types(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'helpers.vive'
            path.write_text("""private fn within(n limit)
  guard n <= limit
private fn identity(within:word cap:word=7) -> result:vacant
  within within cap ? // within(within, cap)?
  return within
private fn independent(within:word) -> value:vacant
  return within +% 1
fn probe x:word -> word = independent(x)?
""")
            observed = subprocess.check_output([ROOT/'core/.lake/build/bin/vive', 'run', path, 'probe', '41'])
            self.assertEqual(json.loads(observed)['result'], 42)

    def test_logical_caller_grounds_an_outcome_test(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'bounded.vive'
            body = """signature Bounds(n:word)
private fn within(value, floor:word=1, limit=255)
  guard floor <= value
  guard value <= limit
private fn next(value) -> word
  return value +% 1
pub fn probe(..arg:Bounds) -> word
  if !try within arg.n limit:arg.n
    return 22
  return next(arg.n)?
"""
            path.write_text(body)
            for n, expected in [(0, 22), (301, 302)]:
                observed = subprocess.check_output([ROOT/'core/.lake/build/bin/vive', 'run', path, 'probe', str(n)])
                self.assertEqual(json.loads(observed)['result'], expected)
            path.write_text(body.replace('n:word', 'n:u8'))
            self.assertNotEqual(self.check(path).returncode, 0)

    def test_nested_place_cannot_supply_a_formals_type(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'shadow.vive'
            body = """private fn valid(value)
  guard value < 128
pub fn probe(n:word) -> word
  if n
    let n:u8 = 7
    valid(n)?
  return n
"""
            path.write_text(body)
            self.assertNotEqual(self.check(path).returncode, 0)
            path.write_text(body.replace('fn valid(value)', 'fn valid(value:word)'))
            self.assertEqual(self.check(path).returncode, 0)
            for binder in ('let n:u8 = 7', 'n side := 7 9'):
                private = body.replace('pub fn probe', 'private fn relay').replace('let n:u8 = 7', binder)
                path.write_text(private)
                self.assertNotEqual(self.check(path).returncode, 0)
                path.write_text(private.replace('    valid(n)?', '    guard n == 7\n  valid(n)?'))
                self.assertEqual(self.check(path).returncode, 0)
            loop = body.replace('pub fn probe', 'private fn relay').replace('if n\n    let n:u8 = 7', 'for n in 0..2')
            path.write_text(loop)
            self.assertNotEqual(self.check(path).returncode, 0)
            path.write_text(loop.replace('    valid(n)?', '    guard n < 2\n  valid(n)?'))
            self.assertEqual(self.check(path).returncode, 0)

    def test_explicit_default_and_holes_admit_same_seven_procedures(self):
        for name in ('explicit.vive', 'default.vive', 'type-holes.vive'):
            with self.subTest(lane=name):
                result = self.check(PACKET/name)
                self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                self.assertIn('checked 7 procedures', result.stdout)

    def test_public_interface_is_unchanged_by_private_type_omission(self):
        interfaces = []
        for name in ('explicit.vive', 'default.vive', 'type-holes.vive'):
            result = subprocess.run([ROOT/'core/.lake/build/bin/declarations', '--snapshot', PACKET/name],
                                    text=True, capture_output=True, timeout=120)
            self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
            interfaces.append(json.loads(result.stdout)['interface'])
        self.assertEqual(interfaces[0], interfaces[1])
        self.assertEqual(interfaces[0], interfaces[2])

    def test_literal_histories_retain_full_refusal_values(self):
        current = (PACKET/'CASES.json').read_bytes()
        original = (ROOT/'surface/tests/inference/private-package/ebml/CASES.json').read_bytes()
        self.assertEqual(current, original)
        rows = json.loads(current)['cases']
        self.assertEqual(len(rows), 8)
        self.assertTrue(any(not row['expected']['ok'] and row['expected']['width'] > 1 for row in rows))
        self.assertTrue(any(max(row['inputs']) > (1 << 63) for row in rows))

    def test_only_private_type_annotations_differ_between_treatments(self):
        explicit = (PACKET/'explicit.vive').read_text()
        candidate = (PACKET/'type-holes.vive').read_text()
        stripped = ''.join(line.replace(':word', '') if line.startswith('private fn ') else line
                           for line in explicit.splitlines(keepends=True))
        self.assertEqual(candidate, stripped)
        self.assertEqual(explicit.count(':word') - candidate.count(':word'), 12)

    def test_refusal_prerequisites_have_valid_explicit_controls(self):
        packet = json.loads((PACKET/'REFUSALS.json').read_text())
        for control in sorted({row['control'] for row in packet['cases']}):
            with self.subTest(control=control):
                result = self.check(PACKET/control)
                self.assertEqual(result.returncode, 0, result.stdout+result.stderr)

    def test_explicit_intermediate_header_can_anchor_the_same_chain(self):
        source = (PACKET/'type-holes.vive').read_text()
        original = 'private fn width_step(byte, maximum, edit marker, edit width)\n'
        annotated = 'private fn width_step(byte:word, maximum:word, edit marker:word, edit width:word)\n'
        self.assertEqual(source.count(original), 1)
        source = source.replace(original, annotated)
        no_calls = source
        mutation = json.loads((PACKET/'MUTATIONS.json').read_text())['versions'][0]
        self.assertEqual(mutation['id'], 'no_calls')
        for edit in mutation['edits']:
            self.assertEqual(no_calls.count(edit['old']), edit['count'])
            no_calls = no_calls.replace(edit['old'], edit['new'])
        with tempfile.TemporaryDirectory() as temporary:
            for name, text in (('typed-step', source), ('typed-step-without-physical-calls', no_calls)):
                with self.subTest(case=name):
                    path = Path(temporary)/(name+'.vive')
                    path.write_text(text)
                    result = self.check(path)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)

    def test_physical_input_grounds_mutual_recursion(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'countdown.vive'
            path.write_text('''private fn lower(edit n)
  if n
    n -%= 1
    again(n:edit n)?

private fn again(edit n)
  lower edit n ?

proc run in val n:word result?:word ok = result err =
  locals value:word
  set value n
  call lower value -> done done
done:
  set result value
  return ok
end
''')
            result = subprocess.check_output([ROOT/'core/.lake/build/bin/vive', 'run', path, 'run', '37'])
            self.assertEqual(json.loads(result), {'status': 'ok', 'result': 0})

    def test_recursive_components_still_require_exact_input_types(self):
        packet = json.loads((PACKET/'REFUSALS.json').read_text())
        for row in packet['cases']:
            with self.subTest(case=row['id']):
                result = self.check(PACKET/row['source'])
                if row['id'] in {'self-cycle','mutual-cycle'}:
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    continue
                self.assertNotEqual(result.returncode, 0, result.stdout+result.stderr)
                if row.get('code'):
                    self.assertIn(row['code'], result.stdout+result.stderr)
                if row.get('expected_code'):
                    self.assertIn(row['expected_code'], result.stdout+result.stderr)


if __name__ == '__main__':
    unittest.main()
