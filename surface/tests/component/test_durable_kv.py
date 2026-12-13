"""Check the real wire and journal boundaries, including the native borrow."""
import ctypes as ct
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from benchmarks.studies.durable_kv.correctness import PUT, record, request

ROOT = Path(__file__).resolve().parents[3]


class DurableKV(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        shutil.copytree(ROOT / 'examples/durable-kv', self.root, dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns('.vive-build'))

    def package(self, action, name, *args):
        return subprocess.run([ROOT/'vive', action, self.root/name,
                               '--cache', self.root/'cache', *args], capture_output=True, text=True)

    def test_invalid_transfers_fail_at_the_call(self):
        journal = 'journal/journal.vive'
        write = 'invoke os_write_pending(file,packet,written,error)?'
        sync = 'invoke os_sync_written(file,written,synced,error)?'
        ack = 'invoke acknowledge(current,receipt,response) else failed'
        lock = 'invoke shared_lock(share,held,store) either'
        unwrap = 'query := codec.key_bytes(packet, move key)?'
        cases = [
            ('service/server.vive', 'write@store.file,sync@store.file', 'write@store.file',
             "effect 'sync' on store.file.fd"),
            (journal, 'db.put(table,packet,key,value)', 'db.put(table,packet,value,key)', 'found bytes'),
            ('index/kv.vive', unwrap, 'let fake:codec.Utf8Key@packet\npack(fake,packet)\n' + unwrap,
             'private to its module'),
            (journal, 'fn missing(', '''fn counterfeit(packet:bytes, take key:codec.Utf8Key@packet) -> request:codec.Request@packet
  request = Get(move key)
fn missing(''', 'private to its module'),
            ('service/server.vive', lock, 'invoke receive(client,stop,packet,16,1) either\n' + lock, 'live record position'),
            (journal, write, 'let written:os.Written@file', 'not definitely live'),
            (journal, sync + '\n  pack(receipt,synced)', 'pack(receipt,written)', 'found std@1/os.Written'),
            (journal, sync, 'let synced:SyncedWrite@file', 'not definitely live'),
            (journal, sync, 'let synced:SyncedWrite@file\npack(synced)', 'private to its module'),
            (journal, 'fn missing(', """fn early(current:&Store, edit response:mutbytes)
  let receipt:Receipt@current
  invoke acknowledge(current,receipt,response)?
fn missing(""", 'not definitely live'),
            (journal, ack, ack + '\n' + ack, 'not definitely live'),
            (journal, ack, 'saved := &receipt\ninvoke acknowledge(current,saved,response)?\n' + ack,
             'cannot be stored or used as a type argument'),
            (journal, ack, 'with edit store as f t failed\n  with edit t\n    t.sequence = 0\n' + ack, 'live read'),
            (journal, ack, 'other := &store\ninvoke acknowledge(other,receipt,response)?', 'different view'),
        ]
        for path, old, new, diagnostic in cases:
            with self.subTest(change=new):
                source = self.root / path
                original = source.read_text()
                at = original.index(old)
                indent = original[original.rfind("\n", 0, at) + 1:at]
                source.write_text(original.replace(old, new.replace("\n", "\n" + indent), 1))
                result = self.package('check', 'service')
                source.write_text(original)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(diagnostic, result.stderr)

    def test_put_borrows_the_original_bytes(self):
        probe = self.root / 'observer'
        probe.mkdir()
        (probe/'vive.toml').write_text('''[package]
language = "1"
name = "observer"
version = "1"
[[module]]
name = "observer"
sources = ["probe.vive"]
[dependencies]
wire = {path="../wire"}
[exports]
"observer.check" = "vive_check"
[native]
trust = ["observer@1/probe.vive"]
''')
        (probe/'probe.vive').write_text('''module observer
import wire.wire as w
extern c noescape fn same(packet:bytes, key:bytes, value:bytes) = kv_same
pub fn check(packet:bytes) -> length:word
  req := w.request(packet)?
  match req
    Get(key) =>
      drop key
      fail
    Stop => fail
    Write(change) =>
      match change
        Delete(key) =>
          drop key
          fail
        Put(token,value) =>
          key := w.key_bytes(packet, move token)?
          same(packet, key, value)?
          return value.len
''')
        obj = probe / 'same.o'
        subprocess.run([os.environ.get('CC', 'cc'), '-x', 'c', '-c', '-fPIC', '-o', obj, '-'],
                       check=True, input=b'''#include <stddef.h>
_Bool kv_same(const unsigned char *p, size_t n, const unsigned char *key, size_t k,
              const unsigned char *v, size_t m) {
  return (!k || key == p+16) && (!m || v == p+16+k) && n == 20+k+m;
}
''')
        library = probe / 'borrow.so'
        result = self.package('build', 'observer', '--provider-object', obj, '-o', library)
        self.assertEqual(result.returncode, 0, result.stderr)
        check = ct.CDLL(str(library)).vive_check
        check.argtypes = [ct.c_void_p, ct.c_size_t, ct.POINTER(ct.c_uint64)]
        check.restype = ct.c_bool
        for key, value in [(b'fruit', b'pear'), ('水'.encode(), b'\xff'), (b'', b'a'), (b'a', b'')]:
            packet = record(request(PUT, key, value))
            n = ct.c_uint64(99)
            self.assertTrue(check(packet, len(packet), ct.byref(n)))
            self.assertEqual(n.value, len(value))
