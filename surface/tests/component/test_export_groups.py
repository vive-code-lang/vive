"""Replay grouped calls and preserve ownership of published files."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.tools import export_groups as groups
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).parents[1] / 'export-groups'
VIVE = HERE.parents[2] / 'vive'
ENTRIES = ['square', 'small', 'doubled', 'classify']


class ExportGroups(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory(prefix='vive groups ')
        self.addCleanup(scratch.cleanup)
        self.base = Path(scratch.name)
        self.source = self.base / 'program.vive'
        shutil.copyfile(HERE / 'program.vive', self.source)

    def test_single_entry_uses_the_edited_buffer_after_relocation(self):
        (self.base / 'helper.vive').write_text('pub fn plus(n:word):word => n +% 11\n')
        original = ('import "helper.vive" (plus)\npub domain Key = 1..=15\n'
                    'pub fn get(n:Key):word => plus(word(n))?\n')
        self.source.write_text(original)
        edited = original.replace('plus(word(n))?', 'plus(plus(word(n))?)?')
        target = self.base / 'child'
        target.mkdir()
        entry, = request('export-group', entries=['get'], source=edited,
                         path=self.source, outputDir=target)['entries']
        result = request('run', path=target / 'saved.vive', source=entry['core'],
                         entry=entry['core_entry'], inputs=[7])
        self.assertEqual(result['observation']['result'], 29)

    def test_open_dispatch_links_through_a_named_buffer(self):
        source = """pub policy proc price<T>(read x:T, out?:word) ok = out err =
  set out 14
  return ok
end
pub fn ask(n:word):word => price(n)?
"""
        with self.assertRaisesRegex(Diagnostic, r'\.vive path'):
            request('export-group', path='<source>', source=source, entries=['ask'])
        path = self.base / 'virtual.vive'
        entry, = request('export-group', path=path, source=source, entries=['ask'],
                         outputDir=self.base)['entries']
        result = request('run', path=self.base / 'saved.vive', source=entry['core'],
                         files={str(path): source}, entry=entry['core_entry'], inputs=[3])
        self.assertEqual(result['observation']['result'], 14)

    def test_separate_and_bundled_entries_replay_the_independent_histories(self):
        cohorts = [('program.vive', 'cases.json', ENTRIES),
                   ('modules/entry.vive', 'modules/cases.json', ['square', 'next']),
                   ('bundle-privacy.vive', 'bundle-privacy.json', ['twice'])]
        for source, table, names in cohorts:
            source = HERE / source
            cases = json.loads((HERE / table).read_text())['cases']
            for bundle in (False, True):
                work = self.base / f'{source.stem}-{bundle}'
                plan = groups.prepare(source, names, output_dir=work, bundle=bundle)
                groups.publish(plan, work)
                manifest = json.loads((work / 'manifest.json').read_text())
                entries = {row['entry']: row for row in manifest['entries']}
                self.assertEqual(list(entries), names)
                for name, row in entries.items():
                    self.assertEqual(row['api'], request('api', path=source, entry=name))
                    mapping = json.loads((work / row['source_map']).read_text())
                    lines = (work / row['core']).read_text().splitlines()
                    self.assertTrue(all(1 <= item['core_line'] <= len(lines) for item in mapping['mappings']))
                for case in cases:
                    row = entries[case['entry']]
                    path = work / manifest.get('core_module', row['core'])
                    args = dict(path=path, entry=row['core_entry'], inputs=[case['input']])
                    with self.subTest(source=source, bundle=bundle, case=case):
                        if case['input'] > 100:
                            self.assertFalse(case['ok'])
                            with self.assertRaisesRegex(Diagnostic, 'S_INPUT'):
                                request('run', **args)
                            continue
                        result = request('run', **args)['observation']
                        self.assertEqual(result['status'], 'ok' if case['ok'] else 'err')
                        value = result['result']
                        if isinstance(value, dict):
                            words = [{'Ok': 0, 'Err': 1}[value['tag']], *value['payload']]
                        else:
                            words = [] if value is None else [int(value)]
                        self.assertEqual(words, case['words'])

    def test_bundle_accepts_hyphenated_public_names(self):
        source = self.base / 'entry.vive'
        source.write_text('pub import "program.vive" (square as `square-it`)\n')
        output = self.base / 'exports'
        groups.publish(groups.prepare(source, ['square-it'], bundle=True, output_dir=output), output)
        called = request('run', path=output / 'exports.vive', entry='bundle_entry_0', inputs=[4])
        self.assertEqual(called['observation'], dict(status='ok', result=16))

    def test_invalid_final_selection_never_publishes(self):
        output = self.base / 'group'
        args = [VIVE, 'emit-core-exports', self.source, '--entry', 'square', '--output-dir', output, '--entry']
        for entry in ['hidden', 'unknown', 'square', '../square']:
            result = subprocess.run([*args, entry], cwd=self.base, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(output.exists())
        receipt = json.loads(subprocess.check_output([*args, 'classify', '--bundle'], cwd=self.base))
        self.assertEqual(receipt['entries'], ['square', 'classify'])
        self.assertTrue((output / receipt['core_module']).is_file())

    def test_plans_follow_the_original_import_targets(self):
        shutil.copytree(HERE / 'modules', self.base / 'modules')
        root = self.base / 'modules/entry.vive'
        values = root.parent / 'values.vive'
        for path in [root, values]:
            old = path.with_suffix('.original.vive')
            new = path.with_suffix('.copy.vive')
            path.rename(old)
            shutil.copyfile(old, new)
            path.symlink_to(old)
            plan = groups.prepare(root, ['square'])
            path.unlink()
            path.symlink_to(new)
            with self.assertRaises(groups.ExportGroupError):
                groups.publish(plan, self.base / 'stale')
            self.assertFalse((self.base / 'stale').exists())

        plan = groups.prepare(root, ['square'])
        values.write_text(values.read_text().replace('word(x) * word(x)', 'word(x) + word(x)'))
        with self.assertRaises(groups.ExportGroupError):
            groups.publish(plan, self.base / 'stale')
        updated = self.base / 'updated'
        plan = groups.prepare(root, ['square'], output_dir=updated)
        groups.publish(plan, updated)
        entry, = plan['manifest']['entries']
        result = request('run', path=updated / entry['core'], entry=entry['core_entry'], inputs=[5])
        self.assertEqual(result['observation']['result'], 10)

    def test_late_change_or_io_failure_retires_incomplete_outputs(self):
        destination = self.base / 'out'
        for failure in ['change', 'io']:
            plan = groups.prepare(self.source, ENTRIES, bundle=True, output_dir=destination)
            original = Path.open
            def open_file(path, *args, **kwargs):
                if path == destination / 'exports.vive':
                    if failure == 'io':
                        raise OSError('interrupted output')
                    with original(self.source, 'a') as stream:
                        stream.write('\n# changed before publication\n')
                return original(path, *args, **kwargs)
            with patch.object(Path, 'open', open_file), self.assertRaises((OSError, groups.ExportGroupError)):
                groups.publish(plan, destination)
            self.assertFalse(destination.exists())

    def test_process_crash_leaves_no_manifest_and_existing_files_survive(self):
        destination = self.base / 'out'
        script = '''import os,sys
from pathlib import Path
from surface.tools import export_groups as groups
plan = groups.prepare(sys.argv[1], ['square','classify'], bundle=True, output_dir=sys.argv[2])
original = Path.open
def terminate(file, *args, **kwargs):
    if file.name == 'exports.vive':
        os._exit(47)
    return original(file, *args, **kwargs)
Path.open = terminate
groups.publish(plan, sys.argv[2])
'''
        run = subprocess.run([sys.executable, '-c', script, self.source, destination], cwd=VIVE.parent)
        self.assertEqual(run.returncode, 47)
        self.assertFalse((destination / 'manifest.json').exists())
        marker = destination / 'keep'
        marker.write_text('previous')
        with self.assertRaises(FileExistsError):
            groups.publish(groups.prepare(self.source, ['square']), destination)
        self.assertEqual(marker.read_text(), 'previous')


if __name__ == '__main__':
    unittest.main()
