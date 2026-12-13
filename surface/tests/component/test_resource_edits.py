"""Check externally selected workers through inspection, edits and native C."""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.tools import edit, resource_edit
from surface.tools.authored_source import Graph
from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'editing/provider-snapshot'
CORE = HERE.parents[3] / 'core'


class ProviderFiles(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.root = shutil.copytree(HERE / 'fixtures', self.base / 'client')
        self.path = self.root / 'client.vive'
        self.provider = self.root / 'provider.vive'

    def inspect(self, entry='choose', **options):
        return resource_edit.inspect(self.path, entry, self.provider, **options)

    def apply(self, entry, expected, body, **options):
        return resource_edit.apply(self.path, entry, expected, body, self.provider, **options)


class ResourceEdits(ProviderFiles):
    def test_three_edit_stages_replay_the_original_native_and_reference_calls(self):
        cases = json.loads((HERE / 'edit-cases.json').read_text())
        bodies = {'helper': '=> 3', 'resource': (HERE / 'resource.body').read_text().rstrip()}
        for stage in cases['stages']:
            if stage['edit']:
                entry = stage['edit']['entry']
                body = bodies[stage['name']]
                before = self.inspect(entry)
                changed = self.apply(entry, before['revision'], body)
                after = self.inspect(entry)
                self.assertEqual(after['revision'], changed['revision'])
                self.assertEqual(after['body'], body)

            product = request('emit-core-export', path=self.path, providerFiles=[self.provider],
                              entry='run', outputDir=self.base)
            source = self.base / 'run.vive'
            source.write_text(product['core'])
            subprocess.run([CORE / '.lake/build/bin/nativeC', 'export-many', source, self.base,
                            product['core_entry'], 'vive_edit'], check=True)
            binary = self.base / 'caller'
            flags = shlex.split(os.environ.get('CFLAGS', '-O2'))
            subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', *flags, '-I', CORE / 'runtime',
                            self.base / 'vive_edit.c', HERE / 'host.c', '-o', binary], check=True)
            words = cases['inputs']
            actual = subprocess.check_output([binary, *map(str, words)], text=True)
            for n, expected, row in zip(words, stage['expected'], actual.splitlines(), strict=True):
                with self.subTest(stage=stage['name'], input=n):
                    self.assertEqual(json.loads(row), dict(input=n, ok=expected is not None,
                                     outputs=expected if expected is not None else cases['sentinels']))
                    if n > 9:
                        with self.assertRaisesRegex(Diagnostic, 'outside Seed'):
                            request('run', path=self.path, providerFiles=[self.provider], entry='run',
                                    inputs=[encode(n)])
                    else:
                        result = request('run', path=self.path, providerFiles=[self.provider], entry='run', inputs=[n])
                        self.assertEqual(result['observation'],
                                         dict(status='ok' if expected is not None else 'err', result=expected))

    def test_private_and_unused_sources_bind_the_edit_revision(self):
        before = self.path.read_bytes()
        old = self.inspect()['revision']
        for file, text in [('provider.vive', 'zero():word => 0'), ('unused.vive', '=> 11'),
                           ('number.vive', '=> 7')]:
            target = self.root / file
            original = target.read_text()
            target.write_text(original.replace(text, text[:-1] + '8'))
            with self.subTest(file=file), self.assertRaises(edit.EditError) as stale:
                self.apply('choose', old, '=> 3')
            self.assertEqual(stale.exception.code, 'E_STALE')
            self.assertEqual(self.path.read_bytes(), before)
            target.write_text(original)
        self.assertEqual(self.inspect()['revision'], old)

    def test_invalid_body_and_leaked_resource_leave_source_untouched(self):
        before = self.path.read_bytes()
        for entry, body in [('choose', '=> 3\npub fn hidden():word => 1'),
                            ('choose', '=> missing'),
                            ('run', '  ticket := acquire(word(seed))?\n  return 0, seed')]:
            revision = self.inspect(entry)['revision']
            with self.subTest(body=body), self.assertRaises((Diagnostic, edit.EditError)):
                self.apply(entry, revision, body)
            self.assertEqual(self.path.read_bytes(), before)

    def test_a_retarget_between_already_loaded_files_invalidates_inspection(self):
        selected = self.root / 'selected.vive'
        selected.symlink_to('number.vive')
        self.provider.write_text(self.provider.read_text().replace('import "unused.vive"',
                                 'import "unused.vive", "selected.vive"'))
        for mode in ['sources', 'checked']:
            stage = resource_edit._capture_inspection(self.path, 'choose', self.provider, engine='surface')
            selected.unlink()
            selected.symlink_to('unused.vive')
            with self.assertRaises(edit.EditError) as stale:
                resource_edit._finish_inspection(stage, mode=mode, engine='surface')
            self.assertEqual(stale.exception.code, 'E_STALE')
            selected.unlink()
            selected.symlink_to('number.vive')

    def test_recheck_prevents_a_late_source_or_provider_change_from_being_published(self):
        select = Graph.selection
        for target in [self.path, self.root / 'unused.vive']:
            original = self.path.read_text()
            before = self.inspect()['revision']

            def mutate(graph, *args, **kwargs):
                reply = select(graph, *args, **kwargs)
                target.write_text(target.read_text() + '\n')
                return reply

            with patch.object(Graph, 'selection', mutate), self.assertRaises(edit.EditError) as stale:
                self.apply('choose', before, '=> 3')
            self.assertEqual(stale.exception.code, 'E_STALE')
            self.assertEqual(self.path.read_text(), original + ('\n' if target == self.path else ''))
            self.assertEqual(set(p.name for p in self.root.iterdir()),
                             set(p.name for p in (HERE / 'fixtures').iterdir()))

    def test_imported_private_code_and_an_identical_retarget_change_the_revision(self):
        shutil.copytree(HERE / 'modules', self.root, dirs_exist_ok=True)
        old = self.inspect()['revision']
        for file, previous, changed in [('units.vive', '=> n', '=> 2'), ('extra.vive', '=1', '=2')]:
            path = self.root / file
            saved = path.read_text()
            path.write_text(saved.replace(previous, changed))
            with self.assertRaises(edit.EditError) as stale:
                self.apply('choose', old, '=> 3')
            self.assertEqual(stale.exception.code, 'E_STALE')
            path.write_text(saved)
        path = self.root / 'units.vive'
        other = shutil.copy2(path, self.root / 'other.vive')
        path.unlink()
        path.symlink_to(other)
        with self.assertRaises(edit.EditError) as stale:
            self.apply('choose', old, '=> 3')
        self.assertEqual(stale.exception.code, 'E_STALE')
        self.apply('choose', self.inspect()['revision'], '=> 3')
        self.assertEqual(other.read_bytes(), (HERE / 'modules/units.vive').read_bytes())

    def test_competing_writers_cannot_use_the_same_revision(self):
        revision = self.inspect()['revision']
        commands = []
        for value in (3, 4):
            body = self.base / f'{value}.txt'
            body.write_text(f'=> {value}')
            commands.append([CORE.parent / 'vive', 'edit', 'apply', self.path, '--entry', 'choose',
                             '--core-library', self.provider, '--expect', revision, '--body-file', body])
        children = [subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE) for cmd in commands]
        results = []
        for child in children:
            out, err = child.communicate()
            reply = json.loads(out or err)
            results.append((child.returncode, reply.get('code', reply['status'])))
        self.assertCountEqual(results, [(0, 'applied'), (2, 'E_STALE')])
        self.assertEqual(self.inspect()['body'], '=> 3' if results[0][0] == 0 else '=> 4')
