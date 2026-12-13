"""Recheck the independent binding packet with a typed Core provider."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/authoring/binding-drafts'
PROVIDER = (PACKET / 'provider.vive').read_text().replace(
    'proc probe in mode:word n:word out?:word ok = out err = out',
    'pub fn probe(val mode n:word) -> out:word ! out = core')
CLIENT = """import provider (probe)
domain Mode = 0..=2
domain Code = 0..=63
pub fn run(raw selector:word):word
  n := u8(raw)?
  mode := Mode(selector)?
  match try probe(word(mode), word(n))
    ok(value) => return word(u16(n) * 256 + u16(u8(value)?))
    err(code) => return word(u16(n) * 256 + u16(Code(code)?))
"""


class ScalarBindings(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.provider, self.client = self.work / 'provider.vive', self.work / 'client.vive'
        self.provider.write_text(PROVIDER)
        self.client.write_text(CLIENT)

    def reference(self, *inputs):
        return json.loads(subprocess.check_output([ROOT / 'vive', 'run', self.client, 'run', *map(str, inputs)]))

    def check_refusal(self):
        check = subprocess.run([ROOT / 'vive', 'check', self.client], capture_output=True, text=True)
        self.assertEqual(check.returncode, 1, check.stdout)
        self.assertRegex(check.stderr, r'(client|provider)\.vive:\d+:')

    def test_reordered_inputs_retained_writes_and_both_exit_values(self):
        cases = json.loads((PACKET / 'CASES.json').read_bytes())['rows']
        c = self.work / 'client.c'
        c.write_bytes(subprocess.check_output([ROOT / 'core/.lake/build/bin/nativeC', 'export',
                                               self.client, 'run', 'vive_draft_run']))
        binary = self.work / 'observe'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-I', ROOT / 'core/runtime',
                        c, PACKET / 'observer.c', '-o', binary], check=True)
        for row in cases:
            with self.subTest(row=row['id']):
                ref = self.reference(*row['inputs'])
                expected = row['words'][0] if row['ok'] else None
                self.assertEqual((ref['status'], ref['result']), ('ok' if row['ok'] else 'err', expected))
                actual = json.loads(subprocess.check_output([binary, *map(str, row['inputs'])]))
                self.assertEqual(actual, dict(ok=row['ok'], words=row['words'],
                                              raw=expected if row['ok'] else 987654321))

    def test_caller_refines_the_provider_error_word(self):
        self.assertEqual(self.reference(17, 2)['status'], 'err')
        self.client.write_text(CLIENT.replace('Code = 0..=63', 'Code = 0..=64'))
        self.assertEqual(self.reference(17, 2), {'status': 'ok', 'result': 4416})

    def test_named_inputs_match_the_imported_roles(self):
        def write(args):
            self.client.write_text(CLIENT.replace('word(mode), word(n)', args))
        write('mode:word(mode), n:word(n)')
        self.assertEqual(self.reference(17, 1)['result'], 4369)
        for args in ('word(n)', 'mode:word(mode), mode:word(n)', 'mode:word(mode), other:word(n)'):
            with self.subTest(args=args):
                write(args)
                self.check_refusal()

    def test_recheck_uses_current_input_permissions_visibility_and_exit_roles(self):
        for old, new in (('val mode', 'mode'), ('pub fn', 'fn'), ('! out = core', '= core')):
            with self.subTest(edit=old):
                self.provider.write_text(PROVIDER.replace(old, new))
                self.check_refusal()


if __name__ == '__main__':
    unittest.main()
