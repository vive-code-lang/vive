"""Transfer a nominal resource to a public helper and replay the frozen histories."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.native import Diagnostic, request

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'
PACKET = ROOT / 'surface/tests/resources/module-take'
OWNER = PACKET / 'ownerlib.vive'
SOURCE = PACKET / 'source.vive'


class ModuleTake(unittest.TestCase):
    def test_public_helper_consumes_owner_on_both_exits(self):
        sig, = request('signature', path=OWNER, entry='finish')['signatures']
        self.assertEqual(sig['parameters'][0], dict(name='owner', type='Numbers', mode='take'))
        for side in ('ok', 'err'):
            self.assertNotIn('owner:Numbers', sig['frame'][side])
        with self.assertRaises(Diagnostic) as caught:
            request('run', path=OWNER, entry='finish', inputs=[0, 7, False])
        self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_client_cannot_unpack_dispose_or_reuse_the_resource(self):
        for body, reason in [
            ('unpack x backing\n  drop backing', 'private to its module'),
            ('drop x', 'no implicit disposer'),
            ('o.finish(move x, 0, false)?\n  o.finish(move x, 0, false)?', 'not definitely live'),
        ]:
            code = SOURCE.read_text() + '\nfn misuse(take x:o.Numbers)\n  ' + body + '\n'
            with self.subTest(body=body), self.assertRaisesRegex(Diagnostic, reason):
                request('run', path=SOURCE, source=code, entry='observe', inputs=[3, 7, 0, 0])

    def test_inferred_error_does_not_expose_a_private_type_name(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / SOURCE.name
            path.write_text(SOURCE.read_text())
            path.with_name(OWNER.name).write_text(OWNER.read_text().replace('pub domain Code', 'domain Code'))
            check_calls(path, [Call('observe', (3, 7, 0, 1), [2, 0, 0, 0])], CORE)
            with self.assertRaisesRegex(Diagnostic, 'o.Code'):
                request('run', path=path, entry='observe', inputs=[3, 7, 0, 1],
                        source=path.read_text() + '\nfn leak(x:o.Code):o.Code => x\n')

    def test_reference_and_native_release_the_backing(self):
        cases = json.loads((PACKET / 'CASES.json').read_text())
        for recipe in cases['accepted']:
            with self.subTest(recipe=recipe['id']), tempfile.TemporaryDirectory() as directory:
                work = Path(directory)
                for name, source in recipe['files'].items():
                    shutil.copyfile(PACKET / source, work / name)
                rows = [r for r in cases['runtime'] if r['accepted'] == recipe['id']]
                source = work / SOURCE.name
                calls = []
                for row in rows:
                    ref = row['reference']
                    result = ref['words'] if ref['status'] == 'returned' else None
                    calls.append(Call('observe', tuple(row['inputs']), result,
                                      deny=row['deny_allocation'], attempts=ref['allocation_attempts']))
                check_calls(source, calls, CORE)
                unit = subprocess.check_output([CORE / '.lake/build/bin/nativeC', 'export',
                                                source, 'observe', 'vive_vector'])
                (work / 'unit.c').write_bytes(unit)
                tape = ''.join(' '.join(map(str, [*r['inputs'], r['deny_allocation']])) + '\n' for r in rows)
                for opt in ('-O0', '-O2'):
                    binary = work / 'observer'
                    subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', opt, '-I', CORE / 'runtime',
                                    '-I', work, ROOT / cases['observer'], '-o', binary], check=True)
                    stdout = subprocess.check_output([binary], input=tape, text=True)
                    self.assertEqual([json.loads(line) for line in stdout.splitlines()],
                                     [r['native'] for r in rows])


if __name__ == '__main__':
    unittest.main()
