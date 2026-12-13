"""Check launch authority across recursion, module imports and body edits."""
import unittest

from surface.tests.fixtures.packages import workspace
from surface.tools import edit
from surface.tools.native_frontend import Diagnostic, request

SOURCE = """module authority
pub domain N = 0..=7
fn worker(x:N):N !{spawn} => x
fn relay(x:N):N => worker(x)?
pub fn run(x:N):N !{spawn} => relay(x)?
pub fn pure(x:N):N => x
"""


def api(source, name):
    return request('api', path='', source=source, entry=name)


class SpawnAuthority(unittest.TestCase):
    def requires_spawn(self, source, name, path=''):
        with self.assertRaises(Diagnostic) as caught:
            request('check', path=path, source=source)
        error = caught.exception
        self.assertIn(f"'{name}' requires !{{spawn}}", error.message)
        self.assertIn('fn ' + name + '(', source.splitlines()[error.token.line - 1])

    def test_recursive_helpers_inherit_only_reachable_authority(self):
        source = """pub domain N = 0..=7
fn a(x:N):N => b(x)?
fn b(x:N):N
  if x == 0
    return leaf(x)?
  return a(x-1)?
fn leaf(x:N):N !{spawn} => x
pub fn run(x:N):N => a(x)?
"""
        self.requires_spawn(source, 'run')
        for allowed in [source.replace('run(x:N):N', 'run(x:N):N !{spawn}'),
                        source.replace(' !{spawn}', '')]:
            result = request('run', path='', source=allowed, entry='run', inputs=[3])
            self.assertEqual(result['observation'], dict(status='ok', result=0))

    def test_changing_the_declared_bound_leaves_the_pure_sibling_alone(self):
        pure = SOURCE.replace(' !{spawn}', '')
        empty = pure.replace('run(x:N):N', 'run(x:N):N !{}')
        self.assertEqual(api(SOURCE, 'pure'), api(pure, 'pure'))
        self.assertEqual(len({api(s, 'run')['fingerprint'] for s in [SOURCE, pure, empty]}), 3)

    def test_explicit_purity_and_unreachable_calls_cannot_hide_authority(self):
        self.requires_spawn(SOURCE.replace('run(x:N):N !{spawn}', 'run(x:N):N'), 'run')
        self.requires_spawn(SOURCE.replace('relay(x:N):N', 'relay(x:N):N !{}'), 'relay')
        self.requires_spawn(SOURCE.replace('pure(x:N):N => x',
                                           'pure(x:N):N => if false then relay(x)? else x'), 'pure')

    def test_module_body_edits_preserve_the_imported_bound(self):
        with workspace() as root:
            (root / 'lib.vive').write_text('module lib\npub fn work(x:word):word !{spawn} => x\n')
            path = root / 'main.vive'
            text = ("import lib\npub fn run(x:word):word ! /* authority */ { spawn } => lib.work(x)?\n"
                    "pub fn other(x:word):word !{}\n  return x\n")
            path.write_text(text)
            public = request('api', path=path)
            self.assertEqual(edit.inspect(path, 'other')['body'], '  return x')
            before = edit.inspect(path, 'run')
            self.assertEqual(before['body'], '=> lib.work(x)?')
            edit.apply(path, 'run', before['revision'], '=> x')
            self.assertEqual(request('api', path=path), public)
            after = edit.inspect(path, 'run')
            edit.apply(path, 'run', after['revision'], before['body'])
            self.assertEqual(edit.inspect(path, 'run')['body'], before['body'])
            self.requires_spawn(text.replace(' ! /* authority */ { spawn }', ''), 'run', path)
