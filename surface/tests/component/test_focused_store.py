"""Independent disk failure/reopen controls; no worker provenance or admission."""
from copy import deepcopy
import errno
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.tools import focused_delivery as d
from surface.tools.focused_store import FileStore

ROOT = Path(__file__).resolve().parents[3]
FIXTURES = ROOT / 'surface/tests/context/focused-delivery/fixtures'


def frame(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode('ascii') + b'\n'


def reference(raw):
    return dict(algorithm='sha256', digest=hashlib.sha256(raw).hexdigest(), bytes=len(raw))


def fixture(name='A01'):
    base = FIXTURES / name
    wire, receipt, focus = [(base / (kind + '.jsonl')).read_bytes() for kind in ('wire', 'receipt', 'focus')]
    body = json.loads(receipt)
    return d.prepare(body['request'], body['reply'], wire, body['presenter']), wire, receipt, focus


@unittest.skipUnless(sys.platform == 'linux', 'FileStore requires the qualified Linux filesystem profile')
class FocusedStore(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='vive-focused-store-')
        self.addCleanup(self.temporary.cleanup)
        self.path = Path(self.temporary.name) / 'store'

    def create(self, **limits):
        store = FileStore(self.path, create=True, **limits)
        self.addCleanup(store.close)
        return store

    def stage(self, store, prepared, read=True):
        transaction = store.begin()
        transaction.write_wire(reference(prepared.wire)['digest'], prepared.wire)
        transaction.write_receipt(prepared.reference['digest'], prepared.receipt)
        if read:
            self.assertEqual(transaction.read_wire(reference(prepared.wire)['digest']), prepared.wire)
            self.assertEqual(transaction.read_receipt(prepared.reference['digest']), prepared.receipt)
        return transaction

    def test_four_frozen_triples_reopen_with_exact_objects_and_limits(self):
        store = self.create(max_objects=8, max_bytes=100000)
        for name in ('A04', 'A09', 'A11', 'A01'):
            prepared, wire, receipt, focus = fixture(name)
            self.assertEqual(d.publish(prepared, store), focus)
            self.assertEqual(d.lookup(reference(receipt), store), receipt)
            self.assertEqual(d.original(reference(wire), store), wire)
        self.assertTrue(store.durability_confirmed)
        self.assertEqual(store.durability_status, 'published-fsync-confirmed-on-this-host')
        self.assertIsNone(store.durability_error)
        self.assertEqual(stat.S_IMODE(self.path.stat().st_mode), 0o700)
        self.assertEqual(stat.S_IMODE((self.path / 'snapshot.json').stat().st_mode), 0o600)
        store.close()
        with FileStore(self.path) as reopened:
            self.assertEqual((reopened.max_objects, reopened.max_bytes), (8, 100000))
            self.assertFalse(reopened.durability_confirmed)
            self.assertEqual(reopened.durability_status, 'reopened-no-fsync-confirmation')
            for name in ('A01', 'A04', 'A09', 'A11'):
                prepared, wire, receipt, _ = fixture(name)
                self.assertEqual(d.lookup(prepared.reference, reopened), receipt)
                self.assertEqual(d.original(reference(wire), reopened), wire)
        with self.assertRaises(d.DeliveryUnavailable):
            FileStore(self.path, max_objects=7)

    def test_stages_are_hidden_and_both_readbacks_are_required(self):
        store = self.create()
        prepared, _, receipt, _ = fixture()
        before = (self.path / 'snapshot.json').read_bytes()
        transaction = self.stage(store, prepared, read=False)
        with self.assertRaises(d.DeliveryUnavailable):
            d.lookup(prepared.reference, store)
        for read in (None, 'wire'):
            if read:
                transaction.read_wire(reference(prepared.wire)['digest'])
            with self.assertRaises(d.DeliveryUnavailable):
                store.commit(transaction)
            self.assertEqual((self.path / 'snapshot.json').read_bytes(), before)
        transaction.read_receipt(prepared.reference['digest'])
        store.commit(transaction)
        self.assertEqual(d.lookup(prepared.reference, store), receipt)

    def test_capacity_refusal_preserves_existing_and_deduplicates(self):
        first, _, receipt, _ = fixture('A01')
        second, _, _, _ = fixture('A04')
        store = self.create(max_objects=2, max_bytes=len(first.wire) + len(first.receipt))
        d.publish(first, store)
        before = (self.path / 'snapshot.json').read_bytes()
        d.publish(first, store)
        self.assertEqual((self.path / 'snapshot.json').read_bytes(), before)
        with self.assertRaises(d.DeliveryUnavailable):
            d.publish(second, store)
        self.assertEqual((self.path / 'snapshot.json').read_bytes(), before)
        self.assertEqual(d.lookup(first.reference, store), receipt)
        with self.assertRaises(d.DeliveryUnavailable):
            d.lookup(second.reference, store)

    def test_success_invalidates_older_transactions_and_closed_store(self):
        store = self.create()
        first, _, _, _ = fixture('A01')
        second, _, _, _ = fixture('A04')
        old = self.stage(store, second)
        d.publish(first, store)
        with self.assertRaises(d.DeliveryUnavailable):
            store.commit(old)
        store.close()
        with self.assertRaises(d.DeliveryUnavailable):
            store.begin()

    def test_prepublication_faults_leave_exact_prior_snapshot(self):
        first, _, receipt, _ = fixture('A01')
        second, _, _, _ = fixture('A04')
        store = self.create()
        d.publish(first, store)
        snapshot = self.path / 'snapshot.json'
        before = snapshot.read_bytes()
        original_write, original_fsync = os.write, os.fsync
        original_read = store._read_file
        for fault in ('write-first', 'write-second', 'file-fsync', 'readback', 'replace'):
            hits = []
            calls = [0]
            def write(fd, raw):
                calls[0] += 1
                target = 2 if fault == 'write-second' else 1
                if fault.startswith('write') and calls[0] == target:
                    hits.append(fault)
                    raise OSError(errno.ENOSPC, 'independent pre-action write fault')
                return original_write(fd, raw[:1] if fault == 'write-second' else raw)
            def fsync(fd):
                if fault == 'file-fsync' and stat.S_ISREG(os.fstat(fd).st_mode):
                    hits.append(fault)
                    raise OSError(errno.EIO, 'independent file fsync fault')
                return original_fsync(fd)
            def read(name):
                raw, inode = original_read(name)
                if fault == 'readback' and name != 'snapshot.json':
                    hits.append(fault)
                    return raw + b'!', inode
                return raw, inode
            def replace(*args, **kwargs):
                hits.append(fault)
                raise OSError(errno.EIO, 'independent pre-action replace fault')
            with self.subTest(fault=fault):
                with patch('os.write', write), patch('os.fsync', fsync), patch.object(store, '_read_file', read):
                    if fault == 'replace':
                        with patch('os.replace', replace), self.assertRaises(d.DeliveryUnavailable):
                            d.publish(second, store)
                    else:
                        with self.assertRaises(d.DeliveryUnavailable):
                            d.publish(second, store)
                self.assertEqual(hits, [fault])
                self.assertEqual(snapshot.read_bytes(), before)
                self.assertEqual(set(p.name for p in self.path.iterdir()), {'snapshot.json'})
                self.assertEqual(d.lookup(first.reference, store), receipt)
                with self.assertRaises(d.DeliveryUnavailable):
                    d.lookup(second.reference, store)

    def test_postpublication_directory_fsync_is_not_rollback(self):
        store = self.create()
        prepared, _, receipt, focus = fixture()
        original_fsync = os.fsync
        hits = []
        def fsync(fd):
            if stat.S_ISDIR(os.fstat(fd).st_mode):
                hits.append('directory')
                raise OSError(errno.EIO, 'independent directory fsync fault')
            return original_fsync(fd)
        with patch('os.fsync', fsync):
            self.assertEqual(d.publish(prepared, store), focus)
        self.assertEqual(hits, ['directory'])
        self.assertFalse(store.durability_confirmed)
        self.assertEqual(store.durability_status, 'published-durability-unconfirmed')
        self.assertEqual(store.durability_error['errno'], errno.EIO)
        self.assertEqual(d.lookup(prepared.reference, store), receipt)
        store.close()
        with FileStore(self.path) as reopened:
            self.assertEqual(d.lookup(prepared.reference, reopened), receipt)

    def test_existing_and_unknown_directories_are_never_repurposed(self):
        self.path.mkdir(mode=0o700)
        for create in (True, False):
            with self.assertRaises(d.DeliveryUnavailable):
                FileStore(self.path, create=create)
        foreign = self.path / 'keep-me'
        foreign.write_bytes(b'owner data')
        for create in (True, False):
            with self.assertRaises(d.DeliveryUnavailable):
                FileStore(self.path, create=create)
        self.assertEqual(foreign.read_bytes(), b'owner data')

    def test_extra_entries_and_crash_staging_are_refused_without_cleanup(self):
        store = self.create()
        before = (self.path / 'snapshot.json').read_bytes()
        for name in ('foreign', '.snapshot-crashed.tmp'):
            foreign = self.path / name
            foreign.write_bytes(b'owner review required')
            with self.subTest(name=name):
                with self.assertRaises(d.DeliveryUnavailable):
                    store.begin()
                with self.assertRaises(d.DeliveryUnavailable):
                    FileStore(self.path)
                self.assertEqual(foreign.read_bytes(), b'owner review required')
                self.assertEqual((self.path / 'snapshot.json').read_bytes(), before)
            foreign.unlink()

    def test_noncanonical_and_corrupt_catalogs_are_refused(self):
        store = self.create()
        for name in ('A01', 'A04'):
            d.publish(fixture(name)[0], store)
        store.close()
        snapshot = self.path / 'snapshot.json'
        before = snapshot.read_bytes()
        valid = json.loads(before)
        changes = [
            lambda x: x.update(extra=1), lambda x: x.update(object_count=True),
            lambda x: x.update(max_objects=True), lambda x: x.update(decoded_bytes=0),
            lambda x: x.update(max_objects=1), lambda x: x['wires'].reverse(),
            lambda x: x['wires'].append(deepcopy(x['wires'][0])),
            lambda x: x['wires'][0].update(digest='0' * 64),
            lambda x: x['wires'][0].update(bytes=True),
            lambda x: x['wires'][0].update(bytes=x['wires'][0]['bytes'] + 1),
            lambda x: x['wires'][0].update(base64='!'),
            lambda x: x['wires'][0].update(base64=x['wires'][0]['base64'] + '='),
            lambda x: x['receipts'][0].update(unknown=None),
        ]
        malformed = [before[:-1], before + b'\n', b' ' + before,
                     before.replace(b'"object_count":4', b'"object_count":4.0'),
                     before.replace(b'"schema":', b'"schema":null,"schema":', 1)]
        for change in changes:
            value = deepcopy(valid)
            change(value)
            malformed.append(frame(value))
        for index, raw in enumerate(malformed):
            with self.subTest(index=index):
                self.assertNotEqual(raw, before)
                snapshot.write_bytes(raw)
                with self.assertRaises(d.DeliveryUnavailable):
                    FileStore(self.path)
                self.assertEqual(snapshot.read_bytes(), raw)
        snapshot.write_bytes(before)
        with FileStore(self.path) as reopened:
            self.assertEqual(d.lookup(fixture()[0].reference, reopened), fixture()[2])

    def test_missing_symlink_hardlink_and_wrong_modes_are_refused(self):
        store = self.create()
        store.close()
        snapshot = self.path / 'snapshot.json'
        backup = self.path.parent / 'saved'
        snapshot.rename(backup)
        with self.assertRaises(d.DeliveryUnavailable):
            FileStore(self.path)
        snapshot.symlink_to(backup)
        with self.assertRaises(d.DeliveryUnavailable):
            FileStore(self.path)
        snapshot.unlink()
        os.link(backup, snapshot)
        with self.assertRaises(d.DeliveryUnavailable):
            FileStore(self.path)
        snapshot.unlink()
        backup.rename(snapshot)
        for path, bad, good in ((snapshot, 0o644, 0o600), (self.path, 0o755, 0o700)):
            path.chmod(bad)
            with self.assertRaises(d.DeliveryUnavailable):
                FileStore(self.path)
            path.chmod(good)
        alias = self.path.parent / 'alias'
        alias.symlink_to(self.path, target_is_directory=True)
        with self.assertRaises(d.DeliveryUnavailable):
            FileStore(alias)

    def test_fifo_snapshot_refuses_in_a_timeout_guarded_child(self):
        self.path.mkdir(mode=0o700)
        os.mkfifo(self.path / 'snapshot.json', mode=0o600)
        code = ('from surface.tools.focused_store import FileStore\n'
                'from surface.tools.focused_delivery import DeliveryUnavailable\n'
                'import sys\n'
                'try: FileStore(sys.argv[1])\n'
                'except DeliveryUnavailable: sys.exit(0)\n'
                'sys.exit(71)\n')
        flags = ['-O'] if sys.flags.optimize else []
        done = subprocess.run([sys.executable, *flags, '-B', '-c', code, str(self.path)],
                              cwd=ROOT, capture_output=True, timeout=5)
        self.assertEqual((done.returncode, done.stdout, done.stderr), (0, b'', b''))
        self.assertTrue(stat.S_ISFIFO((self.path / 'snapshot.json').lstat().st_mode))

    def test_same_bytes_external_replacement_invalidates_open_instance(self):
        store = self.create()
        prepared, _, receipt, _ = fixture()
        d.publish(prepared, store)
        snapshot = self.path / 'snapshot.json'
        replacement = self.path / 'replacement'
        replacement.write_bytes(snapshot.read_bytes())
        replacement.chmod(0o600)
        self.assertNotEqual(replacement.stat().st_ino, snapshot.stat().st_ino)
        replacement.replace(snapshot)
        with self.assertRaises(d.DeliveryUnavailable):
            d.lookup(prepared.reference, store)
        with FileStore(self.path) as reopened:
            self.assertEqual(d.lookup(prepared.reference, reopened), receipt)

    def test_invalid_limits_refuse_before_creating_directory(self):
        for options in (dict(max_objects=True), dict(max_objects=-1), dict(max_objects=129),
                        dict(max_bytes=True), dict(max_bytes=-1), dict(max_bytes=1048577)):
            with self.subTest(options=options), self.assertRaises(d.DeliveryUnavailable):
                FileStore(self.path, create=True, **options)
            self.assertFalse(self.path.exists())


class StorePlatform(unittest.TestCase):
    def test_unsupported_platform_refuses_before_creating_a_directory(self):
        with tempfile.TemporaryDirectory(prefix='vive-store-platform-') as parent:
            path = Path(parent) / 'new-store'
            with patch('sys.platform', 'vive-control-unsupported'):
                with self.assertRaises(d.DeliveryUnavailable):
                    FileStore(path, create=True)
            self.assertFalse(path.exists())


if __name__ == '__main__':
    unittest.main()
