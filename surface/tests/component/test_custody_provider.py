"""Pre-implementation component expectations; no live Core/query admission.

The owned session's snapshot is the sole simulated provider operation. The
existing source revision uses real, read-only Git hash-object; every other
process is forbidden. Full interface literals, closure changes and refusal
causes below were selected before custody_provider.py was authored.
"""
from copy import deepcopy
from dataclasses import FrozenInstanceError
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Provider
from surface.tools import custody_provider
from surface.tools.checked_snapshot import SnapshotUnavailable
from surface.tools.sealed_query import ProviderRejected, QueryUnavailable, SealedQuery


INTERFACE = {
    'procedures': [
        {'name': 'read', 'params': [], 'keyParams': [], 'orderParams': [],
         'formals': [{'name': 'value', 'ty': {'kind': 'word'}, 'entry': False,
                      'ok': True, 'err': True}], 'public': False,
         'source': {'path': 'provider.vive', 'line': 3}},
        {'name': 'unselected', 'params': [], 'keyParams': [], 'orderParams': [],
         'formals': [], 'public': True, 'future': {'ordered': [3, 1]}}],
    'nominals': [{'name': 'Opaque', 'fields': [], 'resource': True,
                  'future': {'retained': [False, None, 17]}}],
    'future': {'flag': True, 'ordered': ['a', 'b'], 'exact': 1152921504606846977},
}
TEXT = 'import helper.vive\r\n# exact é\r\n'
DEPENDENCY = '# independent dependency\n'


class CustodyProviderControls(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='vive-custody-provider-')
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name).resolve()
        self.path = self.directory / 'provider.vive'
        self.path.write_bytes(TEXT.encode('utf-8'))
        self.a = self.directory / 'a.vive'; self.a.write_bytes(DEPENDENCY.encode())
        self.b = self.directory / 'b.vive'; self.b.write_bytes(DEPENDENCY.encode())
        self.alias = self.directory / 'helper.vive'; self.alias.symlink_to('a.vive')
        self.envelope = dict(version=1, entry=str(self.path),
            sources=[[str(self.path), TEXT], [str(self.a), DEPENDENCY]],
            interface=deepcopy(INTERFACE))
        # No capture, memfd, ELF or approval is simulated. A caller-owned real
        # class instance supplies only the mocked snapshot method in these tests.
        self.query = SealedQuery(-1, (0, 0, 0), 'caller-artifact', 'caller-record')
        session_patch = patch.object(self.query, 'snapshot',
            side_effect=lambda *a, **k: deepcopy(self.envelope))
        self.snapshot = session_patch.start(); self.addCleanup(session_patch.stop)
        original = subprocess.Popen
        def only_source_revision(argv, *args, **kwargs):
            if argv != ['git', 'hash-object', '--no-filters', '--stdin']:
                raise AssertionError('component attempted query/build/process: '+repr(argv))
            return original(argv, *args, **kwargs)
        process_guard = patch('subprocess.Popen', side_effect=only_source_revision)
        process_guard.start(); self.addCleanup(process_guard.stop)

    def capture(self, **kwargs):
        return custody_provider.capture(self.path, query=self.query, cwd=self.directory, **kwargs)

    def refuses(self, reason, operation):
        with self.assertRaises(SnapshotUnavailable) as caught:
            operation()
        self.assertEqual(caught.exception.reason, reason)

    def expected_revision(self, envelope=None):
        envelope = self.envelope if envelope is None else envelope
        manifest = json.dumps(dict(entry=envelope['entry'], sources=envelope['sources']),
            sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode('utf-8')
        payload = b'vive-core-provider-source-v1\0' + manifest
        return hashlib.sha1(b'blob '+str(len(payload)).encode()+b'\0'+payload).hexdigest()

    def test_complete_interface_closure_and_existing_revision(self):
        provider = self.capture()
        self.assertEqual(provider.interface, INTERFACE)
        self.assertEqual(provider.requested, self.path)
        self.assertEqual(provider.entry, str(self.path))
        self.assertEqual(provider.sources, ((str(self.path), TEXT), (str(self.a), DEPENDENCY)))
        self.assertEqual(provider.revision, self.expected_revision())
        provider.check_bytes()
        self.assertEqual(self.snapshot.call_count, 1)
        self.assertFalse(hasattr(provider, 'custody_basis'))

    def test_same_session_fixed_cwd_configuration_and_no_session_close(self):
        with patch.object(self.query, 'close') as close:
            provider = self.capture(); current = provider.require_current()
            self.assertEqual(current.revision, provider.revision)
            self.assertEqual(current.interface, INTERFACE)
            self.assertEqual(self.snapshot.call_count, 2)
            self.assertEqual(self.snapshot.call_args_list[0], self.snapshot.call_args_list[1])
            self.assertEqual(self.snapshot.call_args.kwargs['cwd'], self.directory)
            close.assert_not_called()
        # These are two mocked host observations, not worker-reported queries.

    def test_interface_and_library_copies_cannot_mutate_baseline(self):
        provider = self.capture()
        returned = provider.interface
        returned['procedures'][1]['future']['ordered'].append(99)
        library = Provider(provider.requested, provider.interface)
        library.interface['future']['flag'] = False
        self.assertEqual(provider.interface, INTERFACE)
        self.assertIsNot(provider.interface, provider.interface)
        self.assertEqual({p['name'] for p in library.interface['procedures']}, {'read', 'unselected'})
        self.assertEqual(provider.require_current().interface, INTERFACE)
        with self.assertRaises((FrozenInstanceError, AttributeError)):
            provider.revision = 'rewritten'

    def test_original_envelope_mutation_cannot_rewrite_capture(self):
        offered = deepcopy(self.envelope)
        self.snapshot.side_effect = [offered, deepcopy(self.envelope)]
        provider = self.capture()
        offered['interface']['future']['ordered'].reverse()
        offered['sources'][0][1] = 'caller mutation'
        self.assertEqual(provider.interface, INTERFACE)
        self.assertEqual(provider.sources[0][1], TEXT)
        provider.require_current()

    def test_complete_interface_changes_refuse_even_when_revision_is_same(self):
        changes = [
            lambda x: x['procedures'][1].update(public=False),
            lambda x: x['nominals'][0]['future']['retained'].append(18),
            lambda x: x['future'].update(flag=1),
            lambda x: x['procedures'].reverse(),
        ]
        for change in changes:
            with self.subTest(change=change):
                after = deepcopy(self.envelope); change(after['interface'])
                self.snapshot.side_effect = [deepcopy(self.envelope), after]
                provider = self.capture()
                self.assertEqual(provider.revision, self.expected_revision(after))
                self.refuses('provider-changed', provider.require_current)

    def test_source_change_refuses_without_refreshing_baseline(self):
        provider = self.capture(); original = provider.revision
        changed = TEXT + '# changed\n'; self.path.write_bytes(changed.encode())
        self.envelope['sources'][0][1] = changed
        self.refuses('provider-changed', provider.require_current)
        self.assertEqual(provider.revision, original)

    def test_equal_byte_import_retarget_needs_fresh_complete_observation(self):
        provider = self.capture()
        self.alias.unlink(); self.alias.symlink_to('b.vive')
        provider.check_bytes()  # Original canonical target still exists unchanged.
        self.envelope['sources'][1][0] = str(self.b)
        self.refuses('provider-changed', provider.require_current)
        self.assertEqual(self.snapshot.call_count, 2)

    def test_requested_alias_retarget_refuses(self):
        requested = self.directory / 'selected.vive'; requested.symlink_to(self.path.name)
        other = self.directory / 'copy.vive'; other.write_bytes(self.path.read_bytes())
        provider = custody_provider.capture(requested, query=self.query, cwd=self.directory)
        requested.unlink(); requested.symlink_to(other.name)
        self.envelope['entry'] = str(other); self.envelope['sources'][0][0] = str(other)
        self.refuses('provider-changed', provider.require_current)

    def test_added_and_reordered_complete_closures_refuse(self):
        for reordered in (False, True):
            with self.subTest(reordered=reordered):
                original = deepcopy(self.envelope)
                if reordered: original['sources'].append([str(self.b), DEPENDENCY])
                after = deepcopy(original)
                if reordered: after['sources'][1:] = list(reversed(after['sources'][1:]))
                else: after['sources'].append([str(self.b), DEPENDENCY])
                self.snapshot.side_effect = [original, after]
                self.refuses('provider-changed', self.capture().require_current)

    def test_strict_snapshot_schema_and_profile_failures_stay_explicit(self):
        for changed, reason in [
            (dict(version=True), 'snapshot-schema'),
            (dict(interface={}), 'snapshot-schema'),
            (dict(sources=self.envelope['sources']*2), 'snapshot-schema'),
            (dict(interface={**deepcopy(INTERFACE), 'fraction': 0.1}), 'snapshot-profile'),
        ]:
            with self.subTest(changed=changed):
                self.snapshot.side_effect = None
                self.snapshot.return_value = {**deepcopy(self.envelope), **changed}
                self.refuses(reason, self.capture)

    def test_sources_only_or_arbitrary_capture_route_is_not_supported(self):
        for option in (dict(mode='sources'), dict(lake='current'), dict(engine='compiled'),
                       dict(capture=lambda: self.envelope)):
            with self.subTest(option=option), self.assertRaises(TypeError):
                self.capture(**option)
        self.snapshot.assert_not_called()
        with self.assertRaises(TypeError):
            custody_provider.capture(self.path, query=lambda: self.envelope, cwd=self.directory)

    def test_transport_and_provider_rejections_are_not_masked_as_stale(self):
        for error in (QueryUnavailable('query-timeout'), ProviderRejected(b'partial', b'Core rejected'),
                      OSError('unrelated transport failure')):
            for recheck in (False, True):
                with self.subTest(error=error, recheck=recheck):
                    self.snapshot.side_effect = [deepcopy(self.envelope), error] if recheck else error
                    operation = self.capture().require_current if recheck else self.capture
                    with self.assertRaises(type(error)) as caught:
                        operation()
                    self.assertIs(caught.exception, error)

    def test_fifo_swap_after_strict_decode_never_reopens_owned_metadata(self):
        import os

        strict_decode = custody_provider.decode_snapshot
        original_open = Path.open
        swapped = []
        blocking_opens = []

        def swap_after_decode(*args, **kwargs):
            observation = strict_decode(*args, **kwargs)
            if not swapped:
                self.path.unlink()
                os.mkfifo(self.path, 0o600)
                swapped.append(self.path)
            return observation

        def bounded_open(path, *args, **kwargs):
            if path == self.path and path.is_fifo():
                blocking_opens.append(path)
                raise AssertionError('blocking Path.open on selected FIFO after strict decode')
            return original_open(path, *args, **kwargs)

        with patch.object(custody_provider, 'decode_snapshot', side_effect=swap_after_decode), \
                patch.object(Path, 'open', new=bounded_open):
            provider = self.capture()
            self.assertTrue(self.path.is_fifo())
            self.assertEqual(provider.revision, self.expected_revision())
            self.assertEqual(provider.sources[0], (str(self.path), TEXT))
            self.refuses('provider-changed', provider.check_bytes)
            self.refuses('provider-changed', provider.require_current)
        self.assertEqual(swapped, [self.path])
        self.assertEqual(blocking_opens, [])
        self.assertEqual(self.snapshot.call_count, 2)


if __name__ == '__main__':
    unittest.main()
