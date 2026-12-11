"""Exercise mixed typed calls through the real provider, interpreter and native workers."""
import ctypes as ct
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, request

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'
BIN = CORE / '.lake/build/bin'
HERE = ROOT / 'surface/tests/modules/composition'
ENTRY = HERE / 'entry.vive'
PROVIDER = HERE / 'provider.vive'


class ComposableModules(unittest.TestCase):
    def test_imported_owner_transfers_and_branch_cleanup(self):
        options = dict(path=str(ENTRY), provider=str(PROVIDER))
        for n, expected in [(0, 0), (12, 12), (127, None)]:
            for entry in ('consume', 'throughPair', 'throughBatch'):
                with self.subTest(entry=entry, n=n):
                    actual = request('run', **options, entry=entry, inputs=[n])['observation']
                    self.assertEqual(actual, {'status': 'trap'} if expected is None else {'status': 'ok', 'value': expected})

    def test_alias_and_access_errors_stay_local(self):
        for name, original, replacement in [
            ('entry', 'first,second,n', 'first,first,n'),
            ('boxes', 'left,right)?', 'right,left)?'),
            ('boxes', 'done := close(temp)?;', ''),
        ]:
            source = (HERE / (name + '.vive')).read_text()
            self.assertIn(original, source)
            with self.subTest(replacement=replacement), self.assertRaises(Diagnostic) as caught:
                request('check', path=str(ENTRY), provider=str(PROVIDER),
                        files={name+'.vive': source.replace(original, replacement)})
            self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_windows_and_mixed_owners_on_success_and_refusal(self):
        # Each iteration adds its byte minus three. A failed window precedes
        # the call. A bad signed payload refuses while the inner Box is live.
        cases = [(b'\x01\x09', 2, [0, 4], 2), (b'\x00\xc8', 2, None, 2),
                 (b'\x07', 3, None, 0), (b'', 0, [0, 0], 0),
                 (b'\xfe', 1, None, 1), (b'\xff', 1, [1, 0], 1)]
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            unit, rows = folder / 'compute.vive', folder / 'rows.json'
            def emit(provider, mode, entry='compute'):
                subprocess.run([ROOT/'surface/vive', 'emit-core-export', ENTRY, '--entry', entry,
                                '--core-library', provider, '--calls', mode, '--output', unit], check=True)

            emit(PROVIDER, 'shared')
            rows.write_text(json.dumps([dict(id=str(i), bytes=list(data), inputs=[n], mutable=False)
                                        for i, (data, n, _, _) in enumerate(cases)]))
            tape = ROOT / 'surface/tests/stdlib/bytes/Reference.lean'
            observed = json.loads(subprocess.check_output(
                ['lake', 'env', 'lean', '--run', tape, unit, 'surface_export', rows], cwd=CORE))
            self.assertEqual([(r['ok'], r['words'], r['fault']) for r in observed],
                             [(v is not None, v or [], None) for _, _, v, _ in cases])

            # Native-only observation of the actual finalizer order.
            provider = folder / 'logged.vive'
            provider.write_text('private foreign trusted nounwind proc retired c vive_retired in x:word ok = err =\n'
                + PROVIDER.read_text().replace('unpack box x', 'unpack box x\n  call retired x ?'))
            shim = b'''
void (*observer)(uint64_t);
bool vive_retired(uint64_t value) { observer(value); return true; }
'''
            word = ct.c_int64
            released = []
            callback = ct.CFUNCTYPE(None, word)(released.append)

            def build(entry):
                emit(provider, 'inline', entry)
                code = subprocess.check_output([BIN/'nativeC', 'export', unit, 'surface_export', 'vive_' + entry,
                                                 '--trust-foreign-module', provider])
                library = folder / (entry+'.so')
                subprocess.run(['clang', '-x', 'c', '-O2', '-shared', '-fPIC', '-I', CORE/'runtime',
                                '-o', library, '-'], input=code + shim, check=True)
                native = ct.CDLL(str(library))
                ct.c_void_p.in_dll(native, 'observer').value = ct.cast(callback, ct.c_void_p).value
                return native

            native = build('compute')
            fn = native.vive_compute
            fn.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint64, ct.POINTER(word), ct.POINTER(word)]
            fn.restype = ct.c_bool
            for data, count, expected, opened in cases:
                released.clear()
                tag, result = word(77), word(88)
                ok = fn(data, len(data), count, ct.byref(tag), ct.byref(result))
                self.assertEqual((ok, tag.value, result.value),
                                 (False, 77, 88) if expected is None else (True, *expected))
                self.assertEqual(released, [-1] * opened + [2, 1, 0, -2, -1])

            # The last argument can trap after two owners were packed into
            # nested records. The caller then releases their active fields.
            batch = build('throughBatch').vive_throughBatch
            batch.argtypes = [word, ct.POINTER(word)]
            batch.restype = ct.c_bool
            for n in (12, 127):
                released.clear()
                result = word(88)
                ok = batch(n, ct.byref(result))
                self.assertEqual((ok, result.value), (True, 12) if n == 12 else (False, 88))
                self.assertEqual(released, [-2, -1])

    def assert_nested_map(self, source, name, cases, provider=CORE / 'std/owned_hash_map.vive'):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            (folder / 'std').mkdir()
            (folder / 'std/hashmap.vive').write_bytes((ROOT / 'surface/std/hashmap.vive').read_bytes())
            entry = folder / source
            entry.write_bytes((HERE / source).read_bytes())
            unit, lib = folder / 'emitted.vive', folder / 'lookup.so'
            subprocess.run([ROOT/'surface/vive', 'emit-core-export', entry, '--entry', name,
                            '--core-library', provider, '--calls', 'shared', '--output', unit], check=True)
            code = subprocess.check_output([BIN/'nativeC', 'export', unit, 'surface_export', 'vive_lookup'])
            subprocess.run(['clang', '-x', 'c', '-O2', '-shared', '-fPIC', '-I', CORE/'runtime',
                            '-o', lib, '-'], input=code, check=True)
            lookup = ct.CDLL(str(lib)).vive_lookup
            word = ct.c_uint64
            lookup.argtypes = [word] * 3 + [ct.POINTER(word)] * 4
            lookup.restype = ct.c_bool
            for inputs, scalar, payload in cases:
                observed = request('run', path=str(entry), provider=str(provider),
                                   entry='get', inputs=[str(n) if n >= 2**53 else n for n in inputs])['observation']
                self.assertEqual(observed, {'status': 'ok', 'value': scalar})
                result = [word(77) for _ in payload]
                self.assertTrue(lookup(*inputs, *map(ct.byref, result)))
                self.assertEqual([w.value for w in result], payload)

    def test_result_contains_a_named_map_outcome(self):
        key = 2**64-1
        self.assert_nested_map('removal.vive', 'lookup', [
            ((key, 217, key), 217, [0, 0, key, 217]),
            ((key, 217, 0), 1, [0, 1, 0, 0]),
        ])

    def test_nested_loans_close_at_their_owning_loop_or_function_exit(self):
        provider = HERE / 'resident-provider.vive'
        self.assert_nested_map('resident.vive', 'run', [
            ((11, 217, 11), 222, [0, 0, 5, 217]),
            ((11, 7, 11), 0, [1, 0, 0, 0]),
            ((11, 217, 0), 1, [0, 1, 0, 0]),
            ((11, 217, 19), 1, [0, 1, 0, 0]),
        ], provider)
        path = HERE / 'resident.vive'
        changed = path.read_text().replace('value := checked', 'invalid := put(other,key,0); value := checked')
        with self.assertRaises(Diagnostic) as caught:
            request('check', path=str(path), provider=str(provider),
                    files={path.name: changed})
        self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_underscore_owner_survives_payload_wildcards(self):
        path = HERE / 'resident.vive'
        options = dict(path=str(path), provider=str(HERE / 'resident-provider.vive'),
                       source=path.read_text().replace('other', '_'))
        sites = request('authoring-sites', entry='run', **options)
        self.assertIn('_', [binding['name'] for binding in sites['bindings']])
        for value, expected in [(217, 222), (7, 0)]:
            result = request('run', entry='get', inputs=[11, value, 11], **options)
            self.assertEqual(result['observation'], {'status': 'ok', 'value': expected})

    def test_loop_index_shadows_a_consumed_owner(self):
        path = HERE / 'resident.vive'
        source = path.read_text().replace('return Ok(result);',
            'for other in 0..N(2) { if other == 1 { return Ok(Absent()); } } return Ok(result);')
        options = dict(path=str(path), provider=str(HERE / 'resident-provider.vive'), source=source)
        result = request('run', entry='get', inputs=[11, 217, 11], **options)
        self.assertEqual(result['observation'], {'status': 'ok', 'value': 1})
        sites = request('authoring-sites', entry='run', **options)
        inner = next(s for s in sites['statements'] if s['loop'] and s['kind'] == 'return')
        focus = request('authoring-sites', entry='run', focus=inner['head_span'][:2], **options)
        self.assertEqual(focus['statements'], [inner])

    def test_host_index_call_can_transfer_an_owner_before_get(self):
        def record(name, *fields):
            return dict(kind='record', name=name, fields=fields)
        def rows(*values):
            return dict(kind='slice', items=values)
        def word(n):
            return dict(kind='word', value=n)
        group = record('Group', rows(record('Row', word(8)), record('Row', word(21))))
        tree = record('Tree', rows(group))
        # The first failure precedes transfer. The second and third follow
        # transfer, when the caller no longer has a Box to release.
        cases = [(record('Tree', rows()), 0, []), (tree, 2**64-1, []), (tree, 1, []), (tree, 0, [21])]
        with tempfile.TemporaryDirectory() as tmp:
            unit = Path(tmp) / 'host.vive'
            tape = Path(tmp) / 'input.json'
            tape.write_text(json.dumps([dict(id=str(i), procedure='surface_export', inputs=[root, word(index)])
                                        for i, (root, index, _) in enumerate(cases)]))
            subprocess.run([ROOT/'surface/vive', 'emit-core-export', HERE/'capture.vive',
                            '--core-library', HERE/'host-provider.vive', '--entry', 'run',
                            '--calls', 'shared', '--output', unit], check=True)
            observer = ROOT/'surface/tests/host-ordering/HostReference.lean'
            actual = json.loads(subprocess.check_output(
                ['lake', 'env', 'lean', '--run', observer, unit, tape], cwd=CORE))
            self.assertEqual([(r['ok'], r['words'], r['fault']) for r in actual],
                             [(bool(words), words, None) for _, _, words in cases])
