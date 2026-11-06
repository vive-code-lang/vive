"""Black-box mechanics from the preimplementation captured-worker cases.

Tiny probe code is not the Vive checker. No Core query or native product runs.
"""
import base64
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import py_compile
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
LOADER = ROOT / 'surface/tools/captured_loader.py'
MODEL = """from dataclasses import dataclass
STAMP = 'captured-A'
@dataclass
class Value:
    word: int
"""
ENTRY = """from surface.compiler import model
from surface.compiler.model import Value
from surface.compiler import STAMP as INITIALIZER
import importlib
import surface
import surface.tools
def run(request):
    again = importlib.import_module('surface.compiler.model')
    return dict(stamp=model.STAMP, initializer=INITIALIZER,
                same=again is model, same_class=type(Value(7)) is again.Value,
                value=Value(7).word, file=model.__file__, origin=model.__spec__.origin,
                namespaces=[list(surface.__path__), list(surface.tools.__path__)])
"""


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def installation(entry=ENTRY):
    sources = [('surface.compiler', True, "STAMP = 'compiler-A'\n"),
               ('surface.compiler.model', False, MODEL),
               ('surface.tools.probe', False, entry)]
    profile = dict(schema='vive-captured-profile/1', namespaces=['surface', 'surface.tools'],
                   members=[], entrypoint='surface.tools.probe')
    bundle = dict(schema='vive-captured-bundle/1', members=[])
    for name, package, text in sources:
        raw = text.encode()
        profile['members'].append(dict(module=name, package=package, blob=blob(raw),
            path=name.replace('.', '/') + ('/__init__.py' if package else '.py')))
        bundle['members'].append(dict(module=name, source_b64=base64.b64encode(raw).decode()))
    return profile, bundle


class WorkerFixture(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='vive-captured-probes-')
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)

    def invoke(self, profile=None, bundle=None, request=None, *, flags=None, prefix=None):
        if profile is None:
            profile, bundle = installation()
        for name, value in [('profile', profile), ('bundle', bundle), ('request', request or {})]:
            (self.directory / (name + '.json')).write_text(json.dumps(value))
        paths = [str(self.directory / (name + '.json')) for name in ('profile', 'bundle', 'request')]
        flags = (('-O',) if sys.flags.optimize else ()) if flags is None else flags
        command = [sys.executable, '-I', '-S', '-B', *flags]
        if prefix is None:
            command.extend([str(LOADER), *paths])
        else:
            code = ("import runpy, sys, types\n" + prefix + '\n'
                    + 'sys.argv = ' + repr([str(LOADER), *paths]) + '\n'
                    + 'runpy.run_path(' + repr(str(LOADER)) + ", run_name='__main__')\n")
            command.extend(['-c', code])
        run = subprocess.run(command, cwd=self.directory, capture_output=True, timeout=10)
        self.assertEqual(run.stderr, b'', run.stderr.decode(errors='replace'))
        reply = json.loads(run.stdout)
        self.assertEqual(run.returncode, 0 if reply['status'] == 'ok' else 2)
        return reply

    def unavailable(self, profile, bundle, reason=None, **options):
        reply = self.invoke(profile, bundle, **options)
        self.assertEqual(reply['status'], 'unavailable')
        self.assertEqual(set(reply), {'status', 'reason'})
        if reason:
            self.assertEqual(reply['reason'], reason)
        return reply


class CapturedLoading(WorkerFixture):
    def test_captured_relative_and_absolute_imports_share_canonical_classes(self):
        disk = self.directory / 'surface/compiler'
        disk.mkdir(parents=True)
        marker = self.directory / 'checkout-executed'
        (disk.parent / '__init__.py').write_text('from pathlib import Path\nPath(' + repr(str(marker)) + ').touch()\n')
        (disk / '__init__.py').write_text("STAMP = 'disk-B'\n")
        (disk / 'model.py').write_text("STAMP = 'disk-B'\n")
        reply = self.invoke()
        result = reply['result']
        self.assertEqual({k: result[k] for k in ('stamp','initializer','same','same_class','value')},
                         dict(stamp='captured-A', initializer='compiler-A', same=True, same_class=True, value=7))
        self.assertFalse(marker.exists())
        origin = 'vive-captured://' + reply['installation'] + '/'
        self.assertEqual(result['file'], origin + 'surface/compiler/model.py')
        self.assertEqual(result['origin'], result['file'])
        self.assertEqual(result['namespaces'], [[origin+'surface/'], [origin+'surface/tools/']])
        self.assertEqual(reply['configured_members'], 3)
        self.assertEqual(reply['loaded_members'], ['surface.compiler','surface.compiler.model','surface.tools.probe'])

    def test_a_valid_stale_pyc_fools_ordinary_import_but_not_captured_source(self):
        disk = self.directory / 'surface/compiler'
        disk.mkdir(parents=True)
        (disk.parent / '__init__.py').write_text('')
        (disk / '__init__.py').write_text('')
        source = disk / 'model.py'
        for mode in ('timestamp', 'unchecked-hash', 'malformed'):
            with self.subTest(mode=mode):
                source.write_text("STAMP = 'captured-B'\n")
                os.utime(source, (1_700_000_000, 1_700_000_000))
                invalidation = py_compile.PycInvalidationMode.UNCHECKED_HASH if mode == 'unchecked-hash' else py_compile.PycInvalidationMode.TIMESTAMP
                cache = Path(py_compile.compile(str(source), doraise=True, optimize=0,
                                              invalidation_mode=invalidation))
                source.write_text("STAMP = 'captured-A'\n")
                os.utime(source, (1_700_000_000, 1_700_000_000))
                if mode == 'malformed':
                    cache.write_bytes(b'not a pyc')
                code = 'import sys; sys.path.insert(0,' + repr(str(self.directory)) + '); from surface.compiler.model import STAMP; print(STAMP)'
                control = subprocess.run([sys.executable, '-I', '-S', '-B', '-c', code], capture_output=True, timeout=10)
                self.assertEqual(control.returncode, 0, control.stderr)
                self.assertEqual(control.stdout, b'captured-A\n' if mode == 'malformed' else b'captured-B\n')
                self.assertEqual(self.invoke()['result']['stamp'], 'captured-A')

    def test_old_installation_survives_changed_or_deleted_checkout(self):
        profile, bundle = installation()
        disk = self.directory / 'surface/compiler/model.py'
        disk.parent.mkdir(parents=True)
        disk.write_text(MODEL)
        first = self.invoke(profile, bundle)
        disk.write_text(MODEL.replace('captured-A', 'disk-B'))
        self.assertEqual(self.invoke(profile, bundle), first)
        disk.unlink()
        self.assertEqual(self.invoke(profile, bundle), first)
        newer, content = installation(ENTRY + '\n# explicit new installation, same answer\n')
        second = self.invoke(newer, content)
        self.assertNotEqual(first['installation'], second['installation'])
        self.assertEqual(first['result']['stamp'], second['result']['stamp'])

    def test_unknown_or_duplicate_mapping_and_bad_paths_refuse_before_execution(self):
        for mutation in ('module', 'namespace', 'initializer', 'path', 'parent', 'package', 'entry'):
            profile, bundle = installation()
            if mutation == 'module': profile['members'].append(deepcopy(profile['members'][0]))
            if mutation == 'namespace': profile['namespaces'].append('surface')
            if mutation == 'initializer':
                row = dict(module='surface', path='surface/__init__.py', package=True, blob='0'*40)
                profile['members'].append(row)
            if mutation == 'path': profile['members'][1]['path'] = '../surface/compiler/model.py'
            if mutation == 'parent': profile['namespaces'].remove('surface.tools')
            if mutation == 'package': profile['members'][0]['package'] = 1
            if mutation == 'entry': profile['entrypoint'] = 'surface.tools.missing'
            with self.subTest(mutation=mutation): self.unavailable(profile, bundle)

    def test_an_explicitly_approved_initializer_is_a_different_installation(self):
        profile, bundle = installation()
        before = self.invoke(profile, bundle)
        profile['namespaces'].remove('surface')
        raw = b"STAMP = 'approved-root'\n"
        profile['members'].append(dict(module='surface', path='surface/__init__.py', package=True, blob=blob(raw)))
        bundle['members'].append(dict(module='surface', source_b64=base64.b64encode(raw).decode()))
        after = self.invoke(profile, bundle)
        self.assertEqual(after['status'], 'ok')
        self.assertNotEqual(before['installation'], after['installation'])
        self.assertIn('surface', after['loaded_members'])

    def test_late_unknown_import_never_falls_back_to_disk_or_facades(self):
        profile, bundle = installation("import importlib\ndef run(r):\n    return importlib.import_module(r['target'])\n")
        for name in ('surface.compiler.undeclared', 'surface.tools.context', 'surface.compiler.frontend'):
            path = self.directory / (name.replace('.', '/')+'.py')
            path.parent.mkdir(parents=True, exist_ok=True); path.write_text('VALUE = 1\n')
            with self.subTest(name=name):
                self.unavailable(profile, bundle, 'undeclared-import', request=dict(target=name))

    def test_reused_modules_and_unknown_finders_are_refused(self):
        profile, bundle = installation()
        self.unavailable(profile, bundle, 'reused-worker', prefix="sys.modules['surface.compiler.model'] = types.ModuleType('surface.compiler.model')")
        self.unavailable(profile, bundle, 'unexpected-finder', prefix='sys.meta_path.insert(0, object())')
        profile, bundle = installation("import __main__\ndef run(r):\n    return __main__.run({}, {}, {})\n")
        self.unavailable(profile, bundle, 'reused-worker')

    def test_runtime_optimization_is_explicit_and_unsupported_mode_never_runs(self):
        normal = self.invoke(flags=()); optimized = self.invoke(flags=('-O',))
        self.assertEqual(normal['installation'], optimized['installation'])
        self.assertEqual(normal['result'], optimized['result'])
        self.assertEqual(normal['runtime']['optimize'], 0)
        self.assertEqual(optimized['runtime']['optimize'], 1)
        self.assertEqual(normal['runtime']['version'], list(sys.version_info[:3]))
        changed = self.invoke(flags=('-X', 'utf8'))
        self.assertEqual(changed['installation'], normal['installation'])
        self.assertNotEqual(changed['runtime'], normal['runtime'])
        profile, bundle = installation()
        self.unavailable(profile, bundle, 'unsupported-runtime', flags=('-OO',))

    def test_mismatched_missing_and_invalid_source_never_publish_partial_result(self):
        for mode in ('missing', 'extra', 'blob', 'utf8', 'base64'):
            profile, bundle = installation()
            if mode == 'missing': bundle['members'].pop()
            if mode == 'extra': bundle['members'].append(dict(module='surface.extra', source_b64=''))
            if mode == 'blob': profile['members'][0]['blob'] = '0'*40
            if mode == 'utf8': bundle['members'][0]['source_b64'] = '/w=='
            if mode == 'base64': bundle['members'][0]['source_b64'] = '???'
            with self.subTest(mode=mode): self.unavailable(profile, bundle)

    def test_member_and_total_source_budgets_precede_probe_execution(self):
        profile, bundle = installation()
        profile['members'] *= 22
        self.unavailable(profile, bundle, 'member-budget')
        profile, bundle = installation()
        bundle['members'][0]['source_b64'] = base64.b64encode(b'#'*(256*1024+1)).decode()
        self.unavailable(profile, bundle, 'source-budget')
        # Nine individually admissible members exceed the complete source cap.
        profile, bundle = installation()
        for i in range(9):
            raw = b'#' + b'x'*(240*1024-2) + b'\n'
            name = 'surface.large'+str(i)
            profile['members'].append(dict(module=name, path=name.replace('.', '/')+'.py', package=False, blob=blob(raw)))
            bundle['members'].append(dict(module=name, source_b64=base64.b64encode(raw).decode()))
        self.unavailable(profile, bundle, 'source-budget')

    def test_reply_budget_counts_utf8_and_forbids_incidental_output(self):
        profile, bundle = installation("def run(r):\n    return {'text': '\u00e9' * 9000}\n")
        self.unavailable(profile, bundle, 'reply-budget')
        profile, bundle = installation("print('partial facts')\ndef run(r):\n    return {}\n")
        self.unavailable(profile, bundle, 'unexpected-output')

    def test_reply_limit_includes_the_final_framing_newline(self):
        profile, bundle = installation("def run(r):\n    return {'text': 'x' * r['n']}\n")
        self.invoke(profile, bundle, request=dict(n=0))
        paths = [str(self.directory/(name+'.json')) for name in ('profile','bundle','request')]
        def wire(n):
            (self.directory/'request.json').write_text(json.dumps(dict(n=n)))
            flags = ['-O'] if sys.flags.optimize else []
            return subprocess.run([sys.executable,'-I','-S','-B',*flags,str(LOADER),*paths],
                                  capture_output=True, cwd=self.directory, timeout=10)
        baseline = wire(0)
        self.assertEqual(baseline.returncode, 0)
        n = 16384 - len(baseline.stdout)
        at_limit = wire(n)
        self.assertEqual(at_limit.returncode, 0)
        self.assertEqual(len(at_limit.stdout), 16384)
        self.assertEqual(json.loads(at_limit.stdout)['result'], dict(text='x'*n))
        over_limit = wire(n+1)
        self.assertEqual(over_limit.returncode, 2)
        self.assertEqual(json.loads(over_limit.stdout), dict(status='unavailable', reason='reply-budget'))

    def test_profile_git_blob_uses_the_actual_git_object_format(self):
        profile, bundle = installation()
        canonical = json.dumps(profile, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode('ascii')
        actual = subprocess.run(['git', 'hash-object', '--stdin'], input=canonical, capture_output=True, check=True).stdout.decode().strip()
        self.assertEqual(self.invoke(profile, bundle)['installation'], actual)

    def test_independent_four_member_literals_run_without_source_changes(self):
        packet = json.loads((ROOT/'surface/tests/context/captured-compiler/probe-members.json').read_text())
        profile = dict(schema='vive-captured-profile/1', namespaces=['surface','surface.tools'],
                       members=[], entrypoint='surface.tools.probe')
        bundle = dict(schema='vive-captured-bundle/1', members=[])
        for row in packet['members']:
            raw = row['source_utf8'].encode('utf-8')
            self.assertEqual(len(raw), row['utf8_bytes'])
            self.assertEqual(blob(raw), row['git_blob'])
            profile['members'].append(dict(module=row['module'], path=row['path'],
                package=row['kind']=='package', blob=row['git_blob']))
            bundle['members'].append(dict(module=row['module'], source_b64=base64.b64encode(raw).decode()))
        # Adapt only the transport: unchanged independent probes print one line.
        # The wrapper is another captured member, not a free host dependency.
        wrapper = b'''import contextlib, io
from surface.compiler.relative import run as probe
def run(request):
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        probe()
    return {'probe_stdout': output.getvalue()}
'''
        profile['members'].append(dict(module='surface.tools.probe', path='surface/tools/probe.py',
                                       package=False, blob=blob(wrapper)))
        bundle['members'].append(dict(module='surface.tools.probe', source_b64=base64.b64encode(wrapper).decode()))
        reply = self.invoke(profile, bundle)
        self.assertEqual(reply['configured_members'], 5)
        self.assertEqual(reply['result'], dict(probe_stdout=packet['expected_stdout']))

    def test_serialized_input_budgets_and_duplicate_json_keys_refuse(self):
        # Normal invocation writes JSON, so these wire faults use the same
        # process boundary directly and cannot be normalized by a Python dict.
        profile, bundle = installation()
        for name, value in [('profile', profile), ('bundle', bundle), ('request', {})]:
            (self.directory/(name+'.json')).write_text(json.dumps(value))
        paths = [str(self.directory/(name+'.json')) for name in ('profile','bundle','request')]
        for raw, reason in [(b'{"site":1,"site":2}', 'duplicate-key'),
                            (b' '*(256*1024+1), 'input-budget')]:
            (self.directory/'request.json').write_bytes(raw)
            run = subprocess.run([sys.executable,'-I','-S','-B',str(LOADER),*paths],
                                 capture_output=True, cwd=self.directory, timeout=10)
            self.assertEqual(run.returncode, 2)
            self.assertEqual(run.stderr, b'')
            self.assertEqual(json.loads(run.stdout), dict(status='unavailable', reason=reason))


if __name__ == '__main__':
    unittest.main()
