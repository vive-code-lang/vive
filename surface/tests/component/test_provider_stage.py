"""Bounded provider relocation keeps captured bytes and lexical files separate."""
from dataclasses import replace
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.tools import provider_snapshot, provider_stage
from surface.tools.edit import EditError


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

    def test_nested_bundled_imports_keep_their_private_installation(self):
        self.provider.write_text(
            'module root; import std.bytes as b; '
            'pub equal(view x:Bytes,view y:Bytes)->Bool {return b.equal(x,y);}')
        staged = provider_stage.stage_provider(self.provider, self.destination, engine='surface')
        # A new project override affects only the original graph.
        (self.source / 'std').mkdir()
        (self.source / 'std/bytes.vive').write_text(
            'module std.bytes; pub equal(view x:Bytes,view y:Bytes)->Bool {return false;}')
        staged.check_staged(engine='surface')
        with self.assertRaises(EditError) as error:
            staged.original.require_current(mode='sources', engine='surface')
        self.assertEqual(error.exception.code, 'E_STALE')

    def test_siblings_imported_by_qualified_name_keep_their_namespace(self):
        folder = self.source / 'maths' / 'numbers'
        folder.mkdir(parents=True)
        root = folder / 'root.vive'
        root.write_text('module maths.numbers.root; import maths.numbers.leaf as leaf; '
                        'pub fn run(x:word) -> y:word { invoke leaf.pick(x,y)?; }')
        (folder / 'leaf.vive').write_text(
            'module maths.numbers.leaf; pub fn pick(x:word) -> y:word { y = x; }')
        staged = provider_stage.stage_provider(root, self.destination, engine='surface')
        self.assertEqual(staged.staged.interface, staged.original.interface)

    def test_value_imports_keep_their_namespace_when_all_sources_are_siblings(self):
        folder = self.source / 'util'
        folder.mkdir()
        root = folder / 'root.vive'
        root.write_text('import leaf.vive as leaf\nfn flag() -> n:word = leaf.invert(0)?\n')
        (folder / 'leaf.vive').write_text(
            'module util.leaf; import util.bits; pub invert(x:Bool) -> Bool => bits.flip(x);')
        (folder / 'bits.vive').write_text('module util.bits; pub flip(x:Bool) -> Bool => !x;')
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
