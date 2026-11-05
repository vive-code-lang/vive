"""Receiver contract checks; Git reads and pure construction only, no target calls."""
from copy import deepcopy
from importlib import import_module
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
runtime = import_module('surface.tests.resources.count-iteration.runtime')
h = runtime.helpers()


def git(*args):
    result = h['processes'].run_process(['git', *args], cwd=ROOT, timeout=30)
    if result.returncode or result.stderr:
        raise ValueError('pure Git read failed: ' + result.stderr)
    return result.stdout


class CountResourceReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.f = runtime.read_contracts(git, h['contract'])
        cls.f['providers'] = runtime.provider_inventory(cls.f, git)
        cls.f['adapter_controls'] = runtime.decode((ROOT / (runtime.HERE + 'reference-controls.json')).read_text())
        cls.f['adapter_include'] = (ROOT / (runtime.HERE + 'reference-controls.vive.inc')).read_text()
        cls.f['observer'] = (ROOT / (runtime.HERE + 'observer.c')).read_text()
        cls.plan = runtime.obligations(dict(lake='/lake', cc='/cc', python='/python'), cls.f, h['contract'])

    def test_exact_actor_program(self):
        self.assertEqual(len(self.plan), 2553)
        for kind, count in [('reference', 300), ('adapter-reference', 3), ('native', 900),
                            ('build', 108), ('refusal', 45), ('emit', 36)]:
            self.assertEqual(sum(row['kind'] == kind for row in self.plan), count)
        self.assertEqual(len({row['label'] for row in self.plan}), len(self.plan))
        for row in self.plan:
            self.assertTrue(row['argv'] and row['cwd'] and row['timeout'] > 0)

    def test_complete_frozen_inventory(self):
        self.assertEqual(len(self.f['inputs']), 93)
        self.assertEqual(len(self.f['contexts']), 16)
        self.assertEqual(len(self.f['units']), 36)
        fixtures = runtime.expected_fixture_files(self.f, h['reference'])
        self.assertEqual(len(fixtures), 235)
        self.assertIn('$RUN_ROOT/adapter-controls/provider.vive', fixtures)
        self.assertTrue(all(type(text) is str for text in fixtures.values()))

    def test_typed_c_roles(self):
        item = dict(rows=[dict(inputs=[0, 0, 0])], outputs=3)
        text = 'bool vive_loop(uint64_t a,uint64_t b,uint64_t c,uint64_t *x,uint64_t* restrict y,uint64_t * z) {'
        runtime.check_c_abi(text, item)
        for altered in [text.replace('uint64_t a', 'uint32_t a'), text.replace('uint64_t *x', 'const uint64_t *x'),
                        text.replace('uint64_t *x', 'uint64_t x'), text + text]:
            with self.assertRaises(ValueError):
                runtime.check_c_abi(altered, item)

    def test_executable_shim_keeps_its_command_name(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            target = base / 'dispatcher'
            target.write_text('#!/bin/sh\nexit 0\n')
            target.chmod(0o755)
            lake = base / 'lake'
            lake.symlink_to(target.name)
            self.assertEqual(runtime.executable(str(lake)), str(lake))
            self.assertEqual(lake.stat().st_ino, target.stat().st_ino)
            with self.assertRaises(ValueError):
                runtime.executable(str(base / 'missing'))

    def test_import_projection_reverses_exact_other_bytes(self):
        text = '# leave this comment\nimport ../../provider.vive\nproc run in ok - err -\n  fault\nend\n'
        value, changes = runtime.project_imports(text, '/run/native/a/source.vive', '/run/reference/b/source.vive',
                                                '/run/provider.vive', '/run/scripts/p/provider.vive')
        self.assertEqual(value, text.replace('import ../../provider.vive', 'import ../../scripts/p/provider.vive'))
        self.assertEqual(len(changes), 1)
        self.assertEqual(changes[0]['target'], '/run/provider.vive')
        with self.assertRaises(ValueError):
            runtime.project_imports(text, '/run/native/a/source.vive', '/run/reference/b/source.vive',
                                    '/wrong/provider.vive', '/run/scripts/p/provider.vive')

    def test_closure_parent_first_and_missing_import_refusal(self):
        files = [dict(path='tree/root.vive', text='import dep.vive\n'), dict(path='tree/dep.vive', text='# child\n')]
        self.assertEqual(runtime.checked_sources('tree/root.vive', files),
                         [['tree/root.vive', 'import dep.vive\n'], ['tree/dep.vive', '# child\n']])
        with self.assertRaises(ValueError):
            runtime.checked_sources('tree/root.vive', files[:1])

    def test_adapter_fault_marker_is_not_a_literal_answer(self):
        case = next(row for row in self.f['adapter_controls']['cases'] if row['entry'] == 'seventh')
        self.assertEqual(case['expected']['fault'], 'nonempty-string')
        spec = next(row for row in self.plan if row['label'] == 'adapter-control-seventh')
        row = {key: spec[key] for key in ('label', 'argv', 'cwd', 'timeout', 'kind')}
        row.update(outcome='completed', returncode=0, stderr='',
                   stdout='{"inputs":[],"ok":false,"words":[],"fault":"actual site"}')
        runtime.validate_actor(spec, row, {}, self.f, h['contract'], {}, {})
        row['stdout'] = '{"inputs":[],"ok":false,"words":[],"fault":null}'
        with self.assertRaises(ValueError):
            runtime.validate_actor(spec, row, {}, self.f, h['contract'], {}, {})

    def test_refusal_exit_and_exact_code_are_required(self):
        spec = next(row for row in self.plan if row['kind'] == 'refusal')
        case = next(row for row in self.f['refusals'] if row['id'] == spec['refusal'])
        row = {key: spec[key] for key in ('label', 'argv', 'cwd', 'timeout', 'kind')}
        row.update(outcome='completed', returncode=2, stdout='', stderr=h['contract'].json.dumps(
            dict(status='rejected', diagnostic=dict(code=case['intended_R1']['code']))))
        runtime.validate_actor(spec, row, {}, self.f, h['contract'], {}, {})
        wrong = deepcopy(row); wrong['returncode'] = 1
        with self.assertRaises(ValueError):
            runtime.validate_actor(spec, wrong, {}, self.f, h['contract'], {}, {})

    def test_no_summary_only_or_incomplete_pass(self):
        with self.assertRaises(ValueError):
            runtime.validate_report(dict(status=runtime.PASSED))
        with self.assertRaises(ValueError):
            runtime.decode('{"count":1,"count":1}')
        with self.assertRaises(ValueError):
            runtime.decode('{"value":1e999}')
        with self.assertRaises(ValueError):
            runtime.immutable('a' * 39)


if __name__ == '__main__':
    unittest.main()
