"""Named protocol controls only; a real Core query is a separate gate."""
import errno
import fcntl
import hashlib
import json
import mmap
import os
from pathlib import Path
import select
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.tools.sealed_query import ProviderRejected, QueryUnavailable, SealedQuery

ROOT = Path(__file__).resolve().parents[3]


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


@unittest.skipUnless(sys.platform == 'linux', 'requires Linux memfd seals and ELF execution')
class SealedQueryControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temporary = tempfile.TemporaryDirectory(prefix='vive-query-control-build-')
        cls.addClassCleanup(cls.temporary.cleanup)
        cls.build = Path(cls.temporary.name)
        clang = shutil.which('clang')
        if not clang:
            raise RuntimeError('Sealed-query controls require an actual C compiler')
        cls.a, cls.b = cls.build/'probe-A', cls.build/'probe-B'
        for output, stamp in [(cls.a,'captured-A'), (cls.b,'disk-B')]:
            subprocess.run([clang,'-O0','-DQUERY_STAMP="'+stamp+'"',
                str(ROOT/'surface/tests/context/captured-query/control.c'),'-o',str(output)],
                capture_output=True, check=True, timeout=30)

    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='vive-query-protocol-')
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.provider = self.directory/'provider.vive'
        self.provider.write_text('ok\n')
        self.path = self.directory/'query-A'
        shutil.copy2(self.a, self.path)
        self.raw = self.path.read_bytes()
        record = dict(format='protocol-control-build-only',
                      query_artifact=dict(blob=blob(self.raw),bytes=len(self.raw)))
        self.record = json.dumps(record,sort_keys=True).encode()

    def capture(self, **overrides):
        options = dict(expected_blob=blob(self.raw),expected_bytes=len(self.raw),
                       build_record=self.record,expected_record_blob=blob(self.record))
        options.update(overrides)
        return SealedQuery.capture(self.path, **options)

    def test_exact_captured_elf_survives_original_file_replacement_and_deletion(self):
        with self.capture() as query:
            shutil.copy2(self.b, self.path)
            with patch.dict(os.environ, {'LD_PRELOAD':'poison','LAKE':'poison','LEAN_PATH':'poison'}):
                self.assertEqual(query.snapshot(self.provider,cwd=self.directory),dict(stamp='captured-A'))
            self.path.unlink()
            self.assertEqual(query.snapshot(self.provider,cwd=self.directory),dict(stamp='captured-A'))
            with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory)
            self.assertEqual(error.exception.reason,'query-session')

    def test_seals_prohibit_write_resize_mapping_and_further_seal_changes(self):
        with self.capture() as query:
            # Reopen a writable descriptor to test inode seals, not O_RDONLY.
            fd = os.open('/proc/self/fd/'+str(query._fd),os.O_RDWR)
            try:
                for operation in (lambda:os.pwrite(fd,b'X',0),
                                  lambda:os.ftruncate(fd,len(self.raw)-1),
                                  lambda:os.ftruncate(fd,len(self.raw)+1),
                                  lambda:mmap.mmap(fd,len(self.raw),flags=mmap.MAP_SHARED,prot=mmap.PROT_WRITE),
                                  lambda:fcntl.fcntl(fd,fcntl.F_ADD_SEALS,fcntl.F_SEAL_WRITE)):
                    with self.assertRaises(OSError) as error: operation()
                    self.assertEqual(error.exception.errno,errno.EPERM)
            finally: os.close(fd)

    def test_mismatched_approval_record_or_bytes_never_execute(self):
        for options in (dict(expected_blob='0'*40),dict(expected_bytes=len(self.raw)+1),
                        dict(expected_record_blob='0'*40),dict(build_record=b'{}')):
            with self.subTest(options=sorted(options)), self.assertRaises(QueryUnavailable): self.capture(**options)
        self.path.write_bytes(self.raw[:-1])
        with self.assertRaises(QueryUnavailable): self.capture()

    def test_scripts_and_fifo_are_unavailable_without_path_fallback(self):
        self.raw=b'#!/bin/sh\necho {}\n'; self.path.write_bytes(self.raw)
        self.record=json.dumps(dict(query_artifact=dict(blob=blob(self.raw),bytes=len(self.raw)))).encode()
        with self.assertRaises(QueryUnavailable) as error: self.capture()
        self.assertEqual(error.exception.reason,'query-elf')
        self.path.unlink(); os.mkfifo(self.path)
        with self.assertRaises(QueryUnavailable) as error: self.capture()
        self.assertEqual(error.exception.reason,'query-artifact-kind')

    def test_explicit_exit65_is_distinct_from_transport_and_usage_failures(self):
        self.provider.write_text('exit65\n')
        with self.capture() as query:
            with self.assertRaises(ProviderRejected): query.snapshot(self.provider,cwd=self.directory)
            with self.assertRaises(QueryUnavailable): query.snapshot(self.provider,cwd=self.directory)
        for mode in ('exit1','exit2','signal'):
            self.provider.write_text(mode+'\n')
            with self.subTest(mode=mode), self.capture() as query:
                with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory)
                self.assertEqual(error.exception.reason,'query-exit')

    def test_stdout_and_stderr_limits_are_enforced_before_json(self):
        for mode in ('stdout','stderr'):
            self.provider.write_text(mode+'\n')
            options={mode+'_limit':31}
            with self.subTest(mode=mode), self.capture() as query:
                with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory,**options)
                self.assertEqual(error.exception.reason,'query-'+mode+'-budget')

    def test_exact_stdout_cap_is_distinct_from_one_byte_over(self):
        length=len(b'{"stamp":"captured-A"}\n')
        with self.capture() as query:
            self.assertEqual(query.snapshot(self.provider,cwd=self.directory,stdout_limit=length),dict(stamp='captured-A'))
        with self.capture() as query:
            with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory,stdout_limit=length-1)
            self.assertEqual(error.exception.reason,'query-stdout-budget')

    def test_duplicate_trailing_invalid_utf8_and_nonfinite_json_are_unavailable(self):
        for mode in ('duplicate','trailing','badutf8','infinite'):
            self.provider.write_text(mode+'\n')
            with self.subTest(mode=mode), self.capture() as query:
                with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory)
                self.assertEqual(error.exception.reason,'query-json')

    def test_changed_configuration_closed_handle_and_bad_limits_are_unavailable(self):
        with self.capture() as query:
            query.snapshot(self.provider,cwd=self.directory)
            with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=ROOT)
            self.assertEqual(error.exception.reason,'query-config')
        with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory)
        self.assertEqual(error.exception.reason,'query-session')
        for limits in (dict(stdout_limit=True),dict(stderr_limit=-1),dict(seconds=float('nan'))):
            with self.subTest(limits=limits), self.capture() as query:
                with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory,**limits)
                self.assertEqual(error.exception.reason,'query-limits')

    def test_timeout_terminates_the_query(self):
        self.provider.write_text('timeout\n')
        with self.capture() as query:
            with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory,seconds=0.1)
            self.assertEqual(error.exception.reason,'query-timeout')

    def test_lost_or_reused_descriptor_refuses_and_does_not_close_another_file(self):
        query=self.capture(); os.close(query._fd)
        with self.assertRaises(QueryUnavailable): query.snapshot(self.provider,cwd=self.directory)
        query.close()
        query=self.capture()
        foreign=os.open(self.provider,os.O_RDONLY)
        try:
            os.dup2(foreign,query._fd)
            with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory)
            self.assertEqual(error.exception.reason,'query-handle')
            reused=query._fd; query.close()
            self.assertEqual(os.pread(reused,3,0),b'ok\n')
            os.close(reused)
        finally: os.close(foreign)

    def test_timeout_cleans_orphan_pipe_writer_after_group_leader_exits(self):
        self.provider.write_text('orphan\n')
        launch = subprocess.Popen

        def start_orphan(*args, **kwargs):
            process = launch(*args, **kwargs)
            # The leader records its child and exits. Preserve its PID for killpg.
            os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOWAIT)
            return process

        with self.capture() as query, patch.object(subprocess, 'Popen', start_orphan):
            with self.assertRaises(QueryUnavailable) as error: query.snapshot(self.provider,cwd=self.directory,seconds=0.2)
            self.assertEqual(error.exception.reason,'query-timeout')
        child=int(Path(str(self.provider)+'.child').read_text())
        try:
            writer = os.pidfd_open(child)
        except ProcessLookupError:
            return
        try:
            if not select.select([writer], [], [], 1)[0]:
                signal.pidfd_send_signal(writer, signal.SIGKILL)
                self.fail('owned orphan pipe writer survived the query deadline')
        finally:
            os.close(writer)
