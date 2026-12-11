"""Staging and publication of ordered native provider groups."""
import json
from pathlib import Path
import shutil
import subprocess
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import Mock, patch

from surface.tests.component.test_provider_export_groups import library
from surface.tools import export_groups, native_library, provider_stage
from surface.tools.native_library_group import Selection

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/build/library-provider-group'
PROVIDER = ROOT / 'surface/tests/build/library-provider/provider'


def args(**changes):
    values = dict(source=HERE / 'source.vive', entries=['run', 'raw'], entry=None,
                  export_name=None, core_library=PROVIDER / 'root.vive', calls='inline',
                  core_query='compiled', lake='synthetic-lake')
    values.update(changes)
    return SimpleNamespace(**values)


class ProviderLibraryGroup(unittest.TestCase):
    def test_local_file_can_shadow_an_explicit_bundled_provider(self):
        fixture = ROOT / 'core/tests/integration/typed_modules'
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory)
            with patch.object(Path, 'cwd', return_value=project):
                graph = export_groups.ExportSource(fixture / 'selected.vive', ('std/utf8',))
            self.assertTrue(graph.unchanged())
            (project / 'std').mkdir()
            shutil.copyfile(fixture / 'refuse.vive', project / 'std/utf8.vive')
            self.assertFalse(graph.unchanged())

    def test_staging_preserves_provider_selection_and_shared_imports(self):
        fixture = ROOT / 'core/tests/integration/typed_modules'
        for mode, expected in (('inferred', 5), ('bundle', 4), ('shared', 4)):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as directory:
                stage = Path(directory)
                source = stage / 'app' / 'mixed.vive'
                source.parent.mkdir()
                provider = None
                if mode != 'inferred':
                    provider = shutil.copyfile(fixture / 'refuse.vive', stage / 'refuse.vive')
                if mode == 'shared':
                    source.write_text('providers ../refuse\nimport std.utf8\n'
                                      'fn present(x:word) -> n:word = utf8.valid("ASCII")? +% x\n')
                else:
                    shutil.copyfile(fixture / 'selected.vive', source)
                options = args(source=source, core_library=provider, core_query=None, lake=None,
                               entries=['present', 'valid'] if mode == 'bundle' else None,
                               entry=None if mode == 'bundle' else 'present')
                original, staged, _, recheck = native_library.prepare(options, stage, Selection.from_args(options))
                for plan in (original, staged):
                    row = plan['manifest']['entries'][0]
                    export = stage / row['core']
                    export.write_text(plan['files'][row['core']])
                    result = subprocess.check_output([ROOT / 'vive', 'run', export, row['core_entry'], '4'])
                    self.assertEqual(json.loads(result), dict(status='ok', result=expected))
                recheck()

    def test_project_override_after_bundled_provider_selection_prevents_publication(self):
        with tempfile.TemporaryDirectory() as directory, patch.dict('os.environ', LAKE=''):
            stage = Path(directory)
            source = stage / 'bundled.vive'
            shutil.copyfile(HERE / 'bundled.vive', source)
            options = args(source=source, entries=['valid', 'equal'], core_library=None, core_query=None, lake=None)
            plan, _, _, recheck = native_library.prepare(options, stage, Selection.from_args(options))
            (stage / 'std').mkdir()
            shutil.copyfile(ROOT / 'surface/std/utf8.vive', stage / 'std/utf8.vive')
            output = stage / 'output'
            with self.assertRaises(export_groups.ExportGroupError) as error:
                native_library.publish(plan, output, {}, {}, freshness=recheck)
            self.assertEqual(error.exception.code, 'S_STALE')
            self.assertFalse(output.exists())

    def test_frontend_reloads_private_provider_imports_before_publication(self):
        with tempfile.TemporaryDirectory() as directory, patch.dict('os.environ', LAKE=''):
            stage = Path(directory)
            original = shutil.copytree(PROVIDER, stage / 'original')
            options = args(core_query=None, lake=None, core_library=original / 'root.vive')
            plan, _, _, recheck = native_library.prepare(options, stage, Selection.from_args(options))
            leaf = original / 'left.vive'
            leaf.write_text(leaf.read_text().replace('set out 11', 'set out 12'))
            output = stage / 'output'
            with self.assertRaises(export_groups.ExportGroupError) as error:
                native_library.publish(plan, output, {}, {}, freshness=recheck)
            self.assertEqual(error.exception.code, 'S_STALE')
            self.assertFalse(output.exists())

    def stage(self, original, directory, **options):
        # No real Core query: these independently labelled metadata controls
        # cannot establish authoritative provider/native qualification.
        shutil.copytree(PROVIDER, directory)
        interface = library().interface
        old = SimpleNamespace(requested=original, entry=str(original.resolve()), interface=interface,
                              revision='synthetic-only', require_current=Mock())
        new = SimpleNamespace(entry=directory / 'root.vive', interface=interface,
                              require_current=Mock())
        self.snapshot = provider_stage.StagedProvider(old, new, {'root': directory / 'root.vive'},
                                                      source_root=directory.parent / 'source')
        return self.snapshot

    def prepare(self, directory, **changes):
        with patch.object(provider_stage, 'stage_provider', side_effect=self.stage):
            options = args(**changes)
            return native_library.prepare(options, directory, Selection.from_args(options))

    def test_entire_selection_retains_each_contract_and_freshness(self):
        for entries in (['run', 'raw'], ['raw', 'run']):
            with self.subTest(entries=entries), tempfile.TemporaryDirectory() as directory:
                original, staged, provenance, fresh = self.prepare(Path(directory), entries=entries)
                self.assertEqual([i['entry'] for i in original['manifest']['entries']], entries)
                self.assertEqual(original['manifest']['entries'], staged['manifest']['entries'])
                self.assertNotEqual(original['manifest']['entries'][0]['api'],
                                    original['manifest']['entries'][1]['api'])
                self.assertEqual(staged['manifest']['core_module'], 'exports.vive')
                self.assertEqual(provenance['provider_revision'], 'synthetic-only')
                fresh()
                original = self.snapshot.original.require_current.call_args.kwargs
                staged = self.snapshot.staged.require_current.call_args.kwargs
                self.assertEqual(original, staged)
                self.assertEqual((staged['lake'], staged['mode'], staged['engine']),
                                 ('synthetic-lake', 'sources', 'compiled'))

    def test_second_api_entry_identity_or_binding_mismatch_refuses(self):
        real_prepare = export_groups.prepare
        for defect in ('second-api', 'second-name', 'bindings'):
            calls = []
            def changed(*positional, **keywords):
                result = real_prepare(*positional, **keywords)
                calls.append(result)
                if len(calls) == 2:
                    if defect == 'second-api':
                        result['manifest']['entries'][1]['api']['fingerprint'] = 'wrong-second-contract'
                    elif defect == 'second-name':
                        result['manifest']['entries'][1]['entry'] = 'wrong-root'
                    else:
                        result['bindings']['unselected-extra'] = next(iter(result['bindings'].values()))
                return result
            with self.subTest(defect=defect), tempfile.TemporaryDirectory() as directory:
                with patch.object(export_groups, 'prepare', side_effect=changed):
                    with self.assertRaisesRegex(ValueError, 'call plans or public Source contracts'):
                        self.prepare(Path(directory))
                self.assertEqual(len(calls), 2)

    def test_structural_errors_refuse_before_any_provider_preparation(self):
        changes = [dict(entries=[]), dict(entries=['run', 'run']),
                   dict(entries=['../run']), dict(entries=['run', 'Run']),
                   dict(entry='run'), dict(export_name='vive_custom')]
        for change in changes:
            with self.subTest(change=change), tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / 'output'
                with patch.object(provider_stage, 'stage_provider', side_effect=AssertionError('query reached')) as query:
                    with self.assertRaises((ValueError, export_groups.ExportGroupError)):
                        native_library.build(args(output=output, inputs='[]', source_map=None, **change))
                query.assert_not_called()
                self.assertFalse(output.exists())


if __name__ == '__main__':
    unittest.main()
