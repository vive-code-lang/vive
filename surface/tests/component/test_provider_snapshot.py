"""Untrusted transport and stale-file boundaries of provider snapshots."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.tools import core_interface
from surface.tools import provider_snapshot as snapshot
from surface.tools.edit import EditError
from surface.tools.native_frontend import request


class ProviderSnapshots(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name).resolve() / 'provider.vive'
        self.path.write_text('exact source\r\n')
        self.envelope = dict(version=1, entry=str(self.path),
            sources=[[str(self.path), 'exact source\r\n']],
            interface={'procedures': [], 'nominals': [], 'future': {'facts': [3, 1]}})

    def decode(self, value=None):
        return snapshot.decode(self.path, self.envelope if value is None else value)

    def test_saved_integer_requirement_binds_like_a_direct_query(self):
        self.path.write_text("""fn same<T>(left right:T) -> answer:word
  let a:T[1] = [left]
  let b:T[1] = [right]
  let x y:T[]
  slice.open x a 0 1 ?
  slice.open y b 0 1 ?
  slice.equal answer x y
""")
        client = """module client;
pub domain Value = word;
pub domain Empty = 0..0;
compare(left:Value, right:Value)->Result[Value,Empty] = same[word];
pub run(left:Value, right:Value)->Result[Value,Empty] { return compare(left,right); }
"""
        interface = core_interface.read_projection(self.path, engine='surface')
        fields = dict(path='<source>', source=client, provider=str(self.path))
        direct = request('inspect', **fields)['providers']['compare']
        saved = request('inspect', **fields, providerInterface=interface)['providers']['compare']
        self.assertEqual(direct['callee'], 'same<word>')
        self.assertEqual(saved, direct)

    def test_exact_bytes_unknown_interface_facts_and_stable_identity(self):
        value = self.decode()
        self.assertEqual(value.interface, self.envelope['interface'])
        self.assertEqual(value.sources, ((str(self.path), 'exact source\r\n'),))
        self.assertEqual(value.revision, self.decode().revision)

    def test_malformed_partial_duplicate_and_wrong_entry_envelopes_refuse(self):
        changes = [dict(version=True), dict(version=2), dict(sources=[]),
            dict(sources=[self.envelope['sources'][0]] * 2),
            dict(sources=[['relative.vive', 'source']]), dict(sources=[['one']]),
            dict(sources=[[str(self.path), None]]), dict(entry='relative.vive'),
            dict(entry=str(self.path.parent/'another.vive')), dict(interface={})]
        for change in changes:
            with self.subTest(change=change), self.assertRaises((ValueError, RuntimeError)):
                self.decode({**deepcopy(self.envelope), **change})

    def test_bounded_profile_rejects_source_count_and_bytes(self):
        for key in ('MAX_FILES', 'MAX_BYTES'):
            with patch.object(snapshot, key, 0), self.assertRaises(ValueError):
                self.decode()

    def test_changed_missing_or_normalized_source_cannot_validate(self):
        for text in ('exact source\n', 'changed', None):
            with self.subTest(text=text):
                if text is None:
                    self.path.unlink()
                else:
                    self.path.write_text(text)
                with self.assertRaises(EditError) as caught:
                    self.decode()
                self.assertEqual(caught.exception.code, 'E_STALE')

    def test_retargeted_entry_with_identical_bytes_refuses(self):
        alias = self.path.parent/'alias.vive'; alias.symlink_to(self.path)
        value = snapshot.decode(alias, self.envelope)
        other = self.path.parent/'other.vive'; other.write_bytes(self.path.read_bytes())
        alias.unlink(); alias.symlink_to(other)
        with self.assertRaises(EditError):
            value.check_bytes()

    def test_multiple_roots_preserve_private_scopes_and_track_each_requested_path(self):
        providers = Path(__file__).resolve().parents[1] / 'build/library-provider/provider'
        alias = self.path.parent / 'alias.vive'
        alias.symlink_to(providers / 'right.vive')
        value = snapshot.capture(providers / 'left.vive', alias, engine='surface')
        self.assertEqual([p['name'] for p in value.interface['procedures']], ['left', 'right'])
        self.path.write_bytes(alias.read_bytes())
        alias.unlink()
        alias.symlink_to(self.path)
        with self.assertRaises(EditError) as error:
            value.require_current(mode='sources', engine='surface')
        self.assertEqual(error.exception.code, 'E_STALE')

    def test_import_can_switch_between_already_loaded_providers(self):
        self.path.write_text('import left.vive as left\nimport right.vive as right\n'
                             'import selected.vive as selected\n'
                             'proc run in val x:word answer?:word ok x answer err x\n'
                             '  call selected.pick x answer ?\n  return ok\nend\n')
        for i, name in enumerate(('left', 'right')):
            (self.path.parent / f'{name}.vive').write_text(
                f'module {name}; pub fn pick(val x:word)->answer:word {{ answer = {i}; }}')
        alias = self.path.parent / 'selected.vive'
        alias.symlink_to('left.vive')
        before = snapshot.capture(self.path, engine='surface')
        alias.unlink()
        alias.symlink_to('right.vive')
        after = snapshot.capture(self.path, engine='surface')
        self.assertEqual(before.sources, after.sources)
        self.assertEqual(before.interface, after.interface)
        self.assertNotEqual(before.revision, after.revision)
        with self.assertRaises(EditError) as stale:
            before.require_current(engine='surface', mode='sources')
        self.assertEqual(stale.exception.code, 'E_STALE')

    def test_current_check_recaptures_closure_not_only_old_file_bytes(self):
        before = self.decode()
        other = self.path.parent/'unused.vive'; other.write_text('private dependency')
        envelope = deepcopy(self.envelope)
        envelope['sources'].append([str(other), other.read_text()])
        after = self.decode(envelope)
        before.check_bytes()  # Old paths still exist with equal bytes.
        with patch.object(snapshot, 'capture', return_value=after) as capture:
            with self.assertRaises(EditError) as caught:
                before.require_current(lake='pinned-lake')
            self.assertEqual(caught.exception.code, 'E_STALE')
            capture.assert_called_once_with(self.path, lake='pinned-lake')

    def test_refresh_failure_never_runs_snapshot_script(self):
        failed = subprocess.CompletedProcess([], 1, '', 'fresh build failed')
        with patch.object(core_interface.subprocess, 'run', return_value=failed) as run:
            with self.assertRaisesRegex(RuntimeError, 'dependency build failed'):
                snapshot.capture(self.path, lake=sys.executable)
            self.assertEqual(run.call_count, 1)

    def test_source_only_identity_carries_no_declaration_authority(self):
        envelope = deepcopy(self.envelope); del envelope['interface']
        closure = snapshot.decode_sources(self.path, envelope)
        self.assertEqual(closure.revision, self.decode().revision)
        self.assertFalse(hasattr(closure, 'interface'))
        with self.assertRaises(RuntimeError):
            snapshot.decode(self.path, envelope)
        with patch.object(snapshot, 'capture_sources', return_value=closure) as read:
            self.assertIs(self.decode().require_current(mode='sources', lake='pinned'), closure)
            read.assert_called_once_with(self.path, lake='pinned')

    def test_source_only_recheck_rejects_retargeted_closure(self):
        before = self.decode()
        second = self.path.parent/'second.vive'; second.write_bytes(self.path.read_bytes())
        envelope = dict(version=1, entry=str(second), sources=[[str(second), self.envelope['sources'][0][1]]])
        after = snapshot.decode_sources(second, envelope)
        before.check_bytes()
        with patch.object(snapshot, 'capture_sources', return_value=after):
            with self.assertRaises(EditError) as error:
                before.require_current(mode='sources')
            self.assertEqual(error.exception.code, 'E_STALE')

    def test_source_only_envelopes_preserve_bounds_and_exact_bytes(self):
        for changed in (dict(sources=[]), dict(version=True),
                        dict(sources=self.envelope['sources']*2),
                        dict(sources=[[str(self.path), 'exact source\n']])):
            with self.subTest(changed=changed), self.assertRaises((EditError, ValueError)):
                snapshot.decode_sources(self.path, {**self.envelope, **changed})
        for key in ('MAX_FILES', 'MAX_BYTES'):
            with patch.object(snapshot, key, 0), self.assertRaises(ValueError):
                snapshot.decode_sources(self.path, self.envelope)

    def test_unknown_recheck_mode_never_uses_either_transport(self):
        with patch.object(snapshot, 'capture') as checked, patch.object(snapshot, 'capture_sources') as sources:
            with self.assertRaises(ValueError):
                self.decode().require_current(mode='cached')
            checked.assert_not_called(); sources.assert_not_called()

    def test_final_recheck_compares_exact_closure_beside_revision(self):
        before = self.decode()
        for change in (dict(roots=(str(self.path.parent/'other.vive'),)),
                       dict(sources=before.sources+((str(self.path.parent/'extra.vive'), 'extra'),))):
            inconsistent = replace(before, **change)  # Same supplied revision, changed closure.
            for mode, transport in (('checked', 'capture'), ('sources', 'capture_sources')):
                with self.subTest(change=change, mode=mode), patch.object(snapshot, transport, return_value=inconsistent):
                    with self.assertRaises(EditError) as error:
                        before.require_current(mode=mode)
                    self.assertEqual(error.exception.code, 'E_STALE')

    def test_compiled_shapes_decode_the_same_complete_envelopes(self):
        for function, shape in ((snapshot.capture, 'snapshot'), (snapshot.capture_sources, 'sources')):
            with self.subTest(shape=shape), patch.object(snapshot, 'read_projection', return_value=self.envelope) as run:
                result = function(self.path, lake='pinned', engine='compiled')
                self.assertEqual(result.revision, self.decode().revision)
                run.assert_called_once_with(self.path.absolute(), lake='pinned', engine='compiled', projection=shape)
                self.assertEqual(hasattr(result, 'interface'), shape == 'snapshot')

    def test_compiled_missing_or_old_envelopes_never_fall_back(self):
        replies = [{}, {'procedures': [], 'nominals': []}, {**self.envelope, 'version': 0}]
        for reply in replies:
            with self.subTest(reply=reply), patch.object(snapshot, 'read_projection', return_value=reply) as run:
                with self.assertRaises(ValueError): snapshot.capture(self.path, engine='compiled')
                self.assertEqual(run.call_count, 1)
        for function in (snapshot.capture, snapshot.capture_sources):
            with patch.object(core_interface.subprocess, 'run') as run:
                with self.assertRaises(ValueError): function(self.path, engine='fallback')
                run.assert_not_called()

    def test_compiled_engine_survives_source_only_final_recheck(self):
        before = self.decode()
        only = snapshot.decode_sources(self.path, self.envelope)
        with patch.object(snapshot, 'capture_sources', return_value=only) as read:
            self.assertIs(before.require_current(mode='sources', engine='compiled', lake='pinned'), only)
            read.assert_called_once_with(self.path, lake='pinned', engine='compiled')


if __name__ == '__main__':
    unittest.main()
