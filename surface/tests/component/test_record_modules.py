"""Keep imported record identities private and replay their scalar wrappers."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.modules.observe import check_export
from surface.tests.native import Diagnostic, request
from surface.tools import context
from surface.tools.authored_source import Graph

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/records/modules'
CASES = json.loads((HERE / 'CASES.json').read_text())


def install(root, recipe):
    for name, file in recipe['files'].items():
        shutil.copyfile(HERE / file, root / name)
    return root / 'source.vive'


class RecordModules(unittest.TestCase):
    def test_snapshots_ordered_guards_and_colliding_helpers(self):
        for recipe in CASES['accepted']:
            with tempfile.TemporaryDirectory() as tmp, self.subTest(case=recipe['id']):
                work = Path(tmp)
                program = install(work, recipe)
                rows = [r for r in CASES['behaviors'] if r['accepted'] == recipe['id']]
                calls = []
                for row in rows:
                    n, flag = row['inputs']
                    calls.append(Call('run', (n, bool(flag)), row['expected']['value']))
                check_calls(program, calls, ROOT / 'core')
                check_export(work, 'run', 'vive_records', ROOT / CASES['observer'],
                             [(r['inputs'], r['expected']) for r in rows])

    def test_each_module_calls_its_own_private_helper(self):
        program = HERE / 'source-collision.vive'
        functions = context.inspect(program, 'run', dependencies=True)['functions']
        for provider in ('alpha.vive', 'beta.vive'):
            self.assertEqual(functions[provider + '::run']['calls'], [provider + '::echo'])
        with tempfile.TemporaryDirectory() as tmp:
            program = install(Path(tmp), CASES['accepted'][1])
            functions = context.inspect(program, 'run', dependencies=True)['functions']
            self.assertEqual(set(functions['alpha.vive::run']['calls']),
                             {'alpha.vive::checked_ready', 'alpha.vive::echo'})

    def test_client_cannot_name_or_project_the_private_record(self):
        path = HERE / 'source.vive'
        for decl, reason in [
            ('fn make(n:a.Wide):word\n  pair := a.Pair(n, true)\n  return 0', 'a.Pair'),
            ('fn leak(value:a.Pair):word => 0', 'a.Pair'),
            ('fn call(n:a.Wide):word\n  pair := a.echo(n)?\n  return 0', 'a.echo'),
            ('fn project(n:a.Wide):word\n  value := a.run(n, true)?\n  return value.left', 'record'),
        ]:
            with self.subTest(decl=decl), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=path, source=path.read_text() + '\n' + decl + '\n')

    def test_unused_private_record_edit_expires_the_import_snapshot(self):
        with tempfile.TemporaryDirectory() as tmp:
            program = install(Path(tmp), CASES['accepted'][0])
            graph = Graph(program, program.read_bytes())
            prior = context.inspect(program, 'run', dependencies=True)
            alpha = program.with_name('alpha.vive')
            source = alpha.read_text()
            alpha.write_text(source.replace('mark:bool', 'changed:bool'))
            self.assertFalse(graph.unchanged())
            current = context.inspect(program, 'run', dependencies=True)
            self.assertNotEqual(prior['revision'], current['revision'])
            self.assertEqual(prior['functions'], current['functions'])
            alpha.write_text(source.replace('mark:bool', 'mark:Missing'))
            with self.assertRaisesRegex(Diagnostic, 'Missing'):
                request('check', path=program)


if __name__ == '__main__':
    unittest.main()
