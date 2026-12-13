"""Replay the independent scalar-record cases through the typed reader."""
import ctypes as c
import json
import os
import tempfile
from pathlib import Path
import unittest

from core.tests.integration.native_workers import load_workers
from surface.tools.native_frontend import Diagnostic, request

TESTS = Path(__file__).resolve().parents[1]
CORE = TESTS.parents[1] / "core"
PACKET = TESTS / "records" / "CASES.json"

DOMAINS = """domain Wide = 0..=63
domain Count = 0..=17
arithmetic trap
"""
PAIR = DOMAINS + """record Pair left:Count ready:bool derive copy forget
fn echo(val value:Pair):Pair
  saved := value
  value = Pair(0, false)
  return saved
pub fn run(n:Wide, flag:bool):Wide
  original := Pair(Count(n), flag)
  copied := original
  original = Pair(0, false)
  returned := echo(copied)?
  if returned.ready return Wide(returned.left) + 1
  return Wide(returned.left)
"""
GUARDED = PAIR.replace('Count(n), flag)', 'Count(n), checked_ready(n, flag)?)') + """
domain Tiny = 0
fn checked_ready(n:Wide, flag:bool):bool
  if flag
    checked := Tiny(n)
  return flag
"""
QUAD = DOMAINS + """record Quad left:Count ready:bool bonus:Count live:bool derive copy forget
fn echo(value:Quad):Quad => value
pub fn run(n:Wide, flag:bool):Wide
  val := echo(Quad(Count(n), true, 1, flag))?
  total := Wide(val.left) + Wide(val.bonus) + Wide(val.bonus)
  if val.ready
    total += 1
  if val.live
    total += 2
  return total
"""
SOURCES = {'source.vive': PAIR, 'argument-order.vive': GUARDED, 'four-fields.vive': QUAD}


def run(source, number, flag):
    return request("run", path="<source>", source=source, entry="run",
                   inputs=[number, bool(flag)])["observation"]


class ScalarRecords(unittest.TestCase):
    def test_retained_outcomes(self):
        for case in json.loads(PACKET.read_text())['behaviors']:
            with self.subTest(case=case['id']):
                expected = case['expected']
                observed = run(SOURCES[case['source']], *case['inputs'])
                self.assertEqual(observed['status'], 'trap' if expected['status'] == 'trap' else 'ok')
                self.assertEqual(observed.get('result'), expected['value'])

    def test_native_snapshot_publication(self):
        cases = json.loads(PACKET.read_text())['behaviors']
        with tempfile.TemporaryDirectory() as tmp:
            for name, source in SOURCES.items():
                path = Path(tmp) / name
                path.write_text(source)
                for mode in ('-O0', '-O2'):
                    lib = load_workers(CORE, os.environ.get('CC', 'clang'), tmp, path,
                                       names=['run'], flags=('-std=c11', mode))
                    fn = lib.vive_run
                    fn.argtypes = [c.c_uint64, c.c_bool, c.POINTER(c.c_uint64)]
                    fn.restype = c.c_bool
                    for row in cases:
                        if row['source'] != name:
                            continue
                        with self.subTest(case=row['id'], mode=mode):
                            out = c.c_uint64(987654321)
                            ok = fn(*row['inputs'], c.byref(out))
                            self.assertEqual(ok, row['expected']['status'] == 'returned')
                            self.assertEqual(out.value, row['expected']['physical_output'])

    def test_constructor_checks_the_first_argument_before_calling_the_second(self):
        # Give the two failures distinct outcomes so their order is observable.
        source = GUARDED.replace('arithmetic trap', '').replace('pub fn run(', 'pub fn run [trap](')
        self.assertEqual(run(source, 18, True)['status'], 'trap')
        self.assertEqual(run(source, 3, True)['status'], 'err')

    def test_replacing_one_field_preserves_a_prior_copy(self):
        source = PAIR.replace('original = Pair(0, false)', 'original.left = Count(0)')
        self.assertEqual(run(source, 7, True), {'status': 'ok', 'result': 8})

    def test_record_shapes_and_projections(self):
        twin = 'record Twin left:Count ready:bool derive copy forget\n'
        cases = [
            (twin + PAIR.replace('Pair(Count(n), flag)', 'Twin(Count(n), flag)'), 'Pair.*Twin|Twin.*Pair'),
            (PAIR.replace('Count(n), flag)', 'Count(n))'), 'expects 2 fields'),
            ('record Pair n:word n:word derive copy forget\npub fn run():word => 1', 'duplicate record field'),
            (PAIR.replace('returned.left', 'returned.missing'), "no field 'missing'"),
        ]
        for source, reason in cases:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path='<source>', source=source)

    def test_private_helper_is_visible_to_author_but_has_no_host_entry(self):
        for source, record in ((PAIR, 'Pair'), (GUARDED, 'Pair'), (QUAD, 'Quad')):
            with self.subTest(record=record):
                args = dict(path='<source>', source=source)
                api = request('api', **args)
                self.assertEqual([fn['name'] for fn in api['functions']], ['run'])
                self.assertEqual(api['domains']['Wide']['bounds'], [0, 63])
                sig, = request('signature', entry='echo', **args)['signatures']
                self.assertEqual(sig['parameters'][0]['type'], record)
                self.assertEqual(sig['success'][0]['type'], record)
                with self.assertRaisesRegex(Diagnostic, 'private procedure'):
                    request('run', entry='echo', **args)

    def test_explicit_public_record_input(self):
        source = PAIR + "pub fn left(value:Pair):Wide => Wide(value.left)\n"
        observed = request('run', path='<source>', source=source, entry='left',
                           inputs=[{'left': 13, 'ready': True}])['observation']
        self.assertEqual(observed, {'status': 'ok', 'result': 13})
