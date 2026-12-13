"""Reborrow a mutable byte view and recover its original edit authority."""
import ctypes as ct
import json
import subprocess

from surface.tests.fixtures.mutable_views import ByteCalls, MUTABLE, ROOT, Snapshot, native
from surface.tests.native import Diagnostic, check, request

HERE = MUTABLE.parent / 'byte-reborrows'
CASES = json.loads((HERE / 'CASES.json').read_text())


class ByteReborrows(ByteCalls):
    def test_parent_bytes_and_provider_outcomes(self):
        path = self.project((MUTABLE / 'reborrows.vive').read_text(),
                            typed=(MUTABLE / 'typed.vive').read_text())
        self.signatures(path, CASES['api_literals'])
        image = native(path.parent, CASES['entries'])
        for row in CASES['original_rows']:
            with self.subTest(case=row['id']):
                self.replay(path, image, row)
        row, = CASES['native_only']
        with self.subTest(case=row['id']):
            result = Snapshot(99, 189, 0)
            ok = image.vive_nullary(None, 0, ct.byref(result))
            self.assertEqual(ok, row['expected_outer_ok'])
            self.assertEqual((result.ready, result.tag), (1, row['expected_words'][0]))

    def test_readonly_calls_and_local_loans_cannot_grant_write_access(self):
        invalid = [
            """fn touch(edit x:mutbytes)
  x[0] = 3
pub fn peek(x:bytes)
  touch(edit x)?
""",
            """pub fn save(edit x:mutbytes)
  saved := x[..]
  saved[0] = 3
""",
            """pub fn overwrite()
  let dst:mutbytes
  dst = "ab"
  dst[0] = 3
""",
            """pub fn rebind(edit x:mutbytes)
  x = x
""",
            """pub fn observe(edit x:mutbytes):word
  saved := x[..]
  x[0] = 3
  return saved[0]
""",
            """pub fn observe(take x:compact<u8>):word
  on fail drop(x)
  saved:bytes := x
  let item:u8
  compact.next x item ?
  result := saved[0]
  drop(x)
  return result
""",
            """pub fn observe(edit x:u8[2]):word
  saved:bytes := x
  x[0] = 3
  return saved[0]
""",
        ]
        for source in invalid:
            with self.subTest(source=source), self.assertRaises(Diagnostic):
                check(source)

    def test_the_actual_provider_prevents_forged_write_access(self):
        # Keep the adverse workers verbatim apart from making them importable.
        bad = (HERE / 'mutable-provider.vive').read_text().split('\n', 1)[1]
        path = self.project('', provider=bad.replace('\nproc ', '\npub proc '))
        provider = path.parent / 'provider.vive'
        decls = json.loads(subprocess.check_output([ROOT / 'core/.lake/build/bin/declarations', provider]))
        for actor in CASES['provider_admission_actors']:
            name = actor['readonly_target']
            path.write_text(f'import "provider.vive" ({name})\n'
                            f'pub fn peek(data:bytes):word\n  if try invoke {name}(data, raw)\n'
                            '    return raw\n  return 0\n')
            for kind in ('mutbytes', 'bytes'):
                for proc in decls['procedures']:
                    proc['formals'][0]['ty']['kind'] = kind
                with self.subTest(actor=actor['id'], claimed=kind):
                    with self.assertRaisesRegex(Diagnostic, 'expected mutbytes, found bytes'):
                        request('check', path=path, providerFiles=[provider], providerInterface=decls)

    def test_whole_loans_restore_parent_access_after_last_use(self):
        source = """fn same(edit src:mutbytes):mutbytes => src
pub fn run(edit src:mutbytes, i:word):word
  local := src
  local[0] = 3
  returned := same(edit src)?
  returned[i] = 4
  return src[0]
"""
        for i, status, result, edit in [(0, 'ok', 4, 4), (1, 'err', None, 3)]:
            reply = request('run', path='<source>', source=source, entry='run', inputs=['hex:02', i])
            self.assertEqual(reply['observation'], dict(status=status, result=result, mutableBytes=[[edit]]))

    def test_shared_and_mutable_roots_can_coexist(self):
        source = """fn unused(input:bytes):bool => true
pub fn run(edit input:mutbytes, right:bytes):word
  input[0] = right[0]
  return input[0]
"""
        reply = request('run', path='<source>', source=source, entry='run', inputs=['hex:02', 'hex:ff'])
        self.assertEqual(reply['observation'], dict(status='ok', result=255, mutableBytes=[[255]]))
