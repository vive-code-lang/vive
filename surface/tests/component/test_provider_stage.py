"""Bounded provider relocation keeps captured bytes and lexical files separate."""
from dataclasses import replace
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from surface.tools import native_library, provider_snapshot, provider_stage
from surface.tools.native_driver import CORE


class ProviderStageTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.source = self.root / 'source'
        self.source.mkdir()
        self.provider = self.source / 'root.vive'
        self.texts = [('root.vive', 'import left/piece.vive\nimport right/piece.vive\n'),
                      ('left/piece.vive', 'private proc piece\n  set n 11\nend\n'),
                      ('right/piece.vive', 'private proc piece\n  set n 31\nend\n')]
        for name, text in self.texts:
            path = self.source / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode())
        self.destination = self.root / 'stage'
        self.calls = []
        self.change = None

    def capture(self, entry, **options):
        entry = Path(entry)
        self.calls.append((entry, options))
        base = self.source if entry == self.provider else self.destination
        sources = tuple((str(base / name), text) for name, text in self.texts)
        envelope = dict(version=1, entry=str(entry), sources=[list(row) for row in sources],
                        interface=dict(procedures=[], nominals=[]))
        result = provider_snapshot.decode(entry, envelope)
        return self.change(result) if base == self.destination and self.change else result

    def stage(self):
        with patch.object(provider_stage.provider_snapshot, 'capture', side_effect=self.capture):
            return provider_stage.stage_provider(self.provider, self.destination,
                                                  lake='pinned-lake', engine='compiled')

    def test_preserve_distinct_private_files_and_exact_capture_options(self):
        result = self.stage()
        self.assertEqual(len(result.mapping), 3)
        self.assertEqual(result.original.entry, str(self.provider))
        self.assertEqual(result.staged.entry, str(self.destination / 'root.vive'))
        for name, text in self.texts:
            copied = result.mapping[str(self.source / name)]
            self.assertEqual(copied.read_bytes(), text.encode())
            self.assertTrue(copied.is_file())
            self.assertFalse(copied.is_symlink())
            self.assertEqual(copied.stat().st_mode & 0o777, 0o600)
        self.assertNotEqual(result.mapping[str(self.source / 'left/piece.vive')],
                            result.mapping[str(self.source / 'right/piece.vive')])
        self.assertEqual(self.calls, [(self.provider, dict(lake='pinned-lake', engine='compiled', batch=None)),
            (self.destination / 'root.vive', dict(lake='pinned-lake', engine='compiled', batch=None,
                                                  library_root=None))])

    def test_reject_missing_extra_outside_changed_and_wrong_entry_closures(self):
        mutations = {
            'missing': lambda s: replace(s, sources=s.sources[:-1]),
            'extra': lambda s: replace(s, sources=s.sources + ((str(self.destination / 'extra.vive'), 'extra'),)),
            'outside': lambda s: replace(s, sources=(*s.sources[:-1], (str(self.source / 'right/piece.vive'), self.texts[-1][1]))),
            'changed': lambda s: replace(s, sources=((s.sources[0][0], 'changed'), *s.sources[1:])),
            'entry': lambda s: replace(s, roots=(str(self.destination / 'left/piece.vive'),)),
        }
        for name, change in mutations.items():
            with self.subTest(mutation=name):
                self.destination = self.root / ('stage-' + name)
                self.change = change
                with self.assertRaisesRegex(ValueError, 'exact relocated source closure'):
                    self.stage()

    def test_reject_requested_symlink_without_querying_provider(self):
        alias = self.source / 'alias.vive'
        alias.symlink_to(self.provider)
        with patch.object(provider_stage.provider_snapshot, 'capture') as capture:
            with self.assertRaisesRegex(ValueError, 'nonsymlink entry'):
                provider_stage.stage_provider(alias, self.destination)
            capture.assert_not_called()
        self.assertFalse(self.destination.exists())

    def test_refuse_existing_destination_without_mutation(self):
        self.destination.mkdir()
        marker = self.destination / 'keep'
        marker.write_text('preserve')
        with self.assertRaises(FileExistsError):
            self.stage()
        self.assertEqual(marker.read_text(), 'preserve')
        self.assertEqual(list(self.destination.iterdir()), [marker])

    def prepare_client(self, entry, provider, name):
        self.destination.mkdir()
        options = SimpleNamespace(source=entry, core_library=provider, core_query=None, lake=None)
        selection = native_library.Selection([name], ['vive_' + name], False)
        original, plan, _, recheck = native_library.prepare(options, self.destination, selection)
        recheck()
        return original, plan

    def check_result(self, plan, arguments, expected):
        product, = plan['manifest']['entries']
        symbol = 'vive_' + product['entry']
        source, binary = self.root / 'caller.c', self.root / 'caller'
        source.write_text(product['code'] + f"""
int main(void) {{
    struct {symbol}_result r = {symbol}({arguments});
    return !(r.ok && r.out0 == {expected});
}}
""")
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-I', CORE / 'runtime',
                        source, '-o', binary], check=True)
        subprocess.run([binary], check=True)

    def test_provider_and_client_keep_separate_installed_and_quoted_names(self):
        self.provider.write_text('import std.search\n'
                                 'pub fn bound(data:span, key:word):word => search.upper_bound(data,key)?\n')
        (self.source / 'std').mkdir()
        local = self.source / 'std/search.vive'
        local.write_text('pub fn offset():word => 7\n')
        entry = self.source / 'client.vive'
        entry.write_text('import std.search, std.words\nimport "std/search.vive" as local\n'
                         'import proc bound\n'
                         'pub fn both(data:span, key:word):word\n'
                         '  lo := search.lower_bound(data,key)?\n'
                         '  return lo + bound(data,key)? + local.offset()? + words.total(data)?\n')
        original, plan = self.prepare_client(entry, self.provider, 'both')
        local.write_text('pub fn offset():word => 11\n')
        self.assertFalse(original['graph'].unchanged())
        self.assertTrue(plan['graph'].unchanged())
        self.check_result(plan, '(const uint64_t[]){1, 3, 3}, 3, 3', 18)

    def test_client_namespace_survives_a_sibling_provider(self):
        folder = self.source / 'maths' / 'numbers'
        folder.mkdir(parents=True)
        root = folder / 'root.vive'
        root.write_text('module maths.numbers.root\nimport maths.numbers.leaf\nimport proc step\n'
                        'pub fn run(x:word):word => step(leaf.pick(x)?)?\n')
        (folder / 'leaf.vive').write_text('module maths.numbers.leaf\npub fn pick(x:word):word => x\n')
        provider = folder / 'step.vive'
        provider.write_text('pub fn step(x:word):word => x + 1\n')
        _, plan = self.prepare_client(root, provider, 'run')
        self.check_result(plan, '21', 22)

    def test_relative_import_keeps_a_siblings_named_dependencies(self):
        folder = self.source / 'util'
        folder.mkdir()
        root = folder / 'root.vive'
        root.write_text('import "leaf.vive"\npub fn flag():bool => leaf.invert(false)?\n')
        (folder / 'leaf.vive').write_text(
            'module util.leaf\nimport util.bits\npub fn invert(x:bool):bool => bits.flip(x)?\n')
        (folder / 'bits.vive').write_text('module util.bits\npub fn flip(x:bool):bool => !x\n')
        staged = provider_stage.stage_provider(root, self.destination, engine='surface')
        self.assertEqual(staged.staged.interface, staged.original.interface)

    def test_check_staged_reloads_its_authoritative_closure(self):
        staged = self.stage()
        with patch.object(provider_snapshot.ProviderSnapshot, 'require_current', return_value='current') as reload:
            self.assertEqual(staged.check_staged(lake='pinned', engine='compiled'), 'current')
            reload.assert_called_once_with(lake='pinned', engine='compiled')

    def test_private_origin_metadata_is_not_normalized_or_equated(self):
        original = self.capture
        def different_interface(entry, **options):
            result = original(entry, **options)
            return replace(result, interface=dict(result.interface, origin=str(entry)))
        with patch.object(provider_stage.provider_snapshot, 'capture', side_effect=different_interface):
            staged = provider_stage.stage_provider(self.provider, self.destination)
        self.assertNotEqual(staged.original.interface, staged.staged.interface)
        self.assertEqual(staged.original.interface['origin'], str(self.provider))
        self.assertEqual(staged.staged.interface['origin'], str(self.destination / 'root.vive'))


if __name__ == '__main__':
    unittest.main()
