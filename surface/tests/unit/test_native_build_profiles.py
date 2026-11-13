"""Compiler-boundary policy and atomic publication, without native tool execution."""
from contextlib import redirect_stdout
import io
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
from surface.compiler import native_driver as driver


class BuildProfiles(unittest.TestCase):
    def exercise(self,opt,platform,*,fail=False):
        with tempfile.TemporaryDirectory() as scratch:
            target=Path(scratch)/'application';target.write_bytes(b'previous artifact');target.chmod(0o751)
            commands=[]
            def command(argv,**kwargs):
                words=list(map(str,argv));commands.append(words)
                if words[0]=='/selected/cc':
                    if fail:raise RuntimeError('compiler/linker refused options')
                    Path(words[-1]).write_bytes(b'new artifact')
                return ''
            args=SimpleNamespace(command='build',opt=opt,output=target)
            with patch.object(driver.sys,'platform',platform),patch.object(driver,'tool',side_effect=lambda name:'/tool/'+name),patch.object(driver,'command',side_effect=command),patch.dict(os.environ,{'CC':'/selected/cc'}),redirect_stdout(io.StringIO()):
                if fail:
                    with self.assertRaisesRegex(RuntimeError,'refused options'):driver.execute(args,'fixture Core','N')
                    self.assertEqual(target.read_bytes(),b'previous artifact');self.assertEqual(target.stat().st_mode&0o777,0o751)
                else:
                    self.assertEqual(driver.execute(args,'fixture Core','N'),0)
                    self.assertEqual(target.read_bytes(),b'new artifact');self.assertTrue(os.access(target,os.X_OK))
            return [words for words in commands if words[0]=='/selected/cc'][0]

    def test_existing_levels_have_no_new_size_flags(self):
        for level in ['0','2']:
            for platform in ['linux','darwin']:
                with self.subTest(level=level,platform=platform):
                    words=self.exercise(level,platform);self.assertIn('-O'+level,words)
                    self.assertFalse(any(flag in words for flag in ['-ffunction-sections','-fdata-sections','-Wl,--gc-sections','-Wl,-dead_strip']))

    def test_size_uses_platform_linker_and_optimizes_both_sources(self):
        linux=self.exercise('s','linux');darwin=self.exercise('s','darwin')
        for words in [linux,darwin]:
            self.assertIn('-Os',words);self.assertTrue(any(word.endswith('/runtime/runtime.c') for word in words))
        for flag in ['-ffunction-sections','-fdata-sections','-Wl,--gc-sections']:self.assertIn(flag,linux)
        self.assertNotIn('-Wl,-dead_strip',linux);self.assertIn('-Wl,-dead_strip',darwin);self.assertNotIn('-Wl,--gc-sections',darwin)

    def test_unknown_size_platform_stops_before_any_tool(self):
        with patch.object(driver.sys,'platform','unknown'),patch.object(driver,'tool',side_effect=AssertionError('tool launched')):
            with self.assertRaisesRegex(RuntimeError,'unsupported'):driver.execute(SimpleNamespace(command='build',opt='s',output=Path('unused')),'fixture','N')

    def test_compile_or_link_failure_preserves_existing_bytes_and_mode(self):
        for level in ['0','2','s']:
            with self.subTest(level=level):self.exercise(level,'linux',fail=True)
