"""Compare imported integer functions and separately typed client controls."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.numeric.exports import NUMERIC, check_exports, workers
from surface.tools import context, edit
from surface.tools.native_frontend import Diagnostic, request

PACKET = NUMERIC.parent / 'inference/public-numeric-schemes'
CASES = json.loads((PACKET / 'CASES.json').read_text())


def run(path, entry, inputs, **options):
    return request('run', path=path, entry=entry, inputs=inputs, **options)['observation']


class PublicIntegers(unittest.TestCase):
    def test_imported_instances_and_concrete_controls(self):
        for module in ('client_a', 'client_b'):
            rows = [row for row in CASES['rows'] if row['root'] == module]
            if module == 'client_a':
                rows.append(dict(rows[0], id='repeat', entry='run_repeat'))
            for folder in (PACKET, PACKET / 'controls'):
                path = folder / (module + '.vive')
                with tempfile.TemporaryDirectory() as tmp:
                    lib = workers(Path(tmp), path, {row['entry'] for row in rows})
                    for row in rows:
                        with self.subTest(folder=folder.name, case=row['id']):
                            name, words = row['entry'], row['expected']['words']
                            inputs = [bool(row['inputs'][0])] if name == 'run_choose' else row['inputs']
                            expected = {'status': 'ok', 'result': words[0]} if words else {'status': 'trap'}
                            self.assertEqual(run(path, name, inputs), expected)
                            check_exports(self, lib, name, inputs, words)

    def test_open_definitions_have_no_scalar_entry(self):
        path = PACKET / 'numeric_library.vive'
        for name in CASES['native_entry_refusals']:
            with self.subTest(name=name), self.assertRaisesRegex(Diagnostic, 'S_ENTRY'):
                run(path, name, [])

    def test_the_caller_type_constrains_the_stored_literal(self):
        path = PACKET / 'client_a.vive'
        source = path.read_text() + '\ndomain Positive = 2..=9\n'
        byte = 'pub fn small(n:Byte):Byte => lib.deferred(n)?\n'
        positive = 'pub fn positive(n:Positive):Positive => lib.deferred(n)?\n'
        self.assertEqual(run(path, 'small', [255], source=source + byte), {'status': 'ok', 'result': 1})
        for calls in (byte + positive, positive + byte):
            with self.assertRaisesRegex(Diagnostic, '1.*outside'):
                request('check', path=path, source=source + calls)

    def test_unused_bodies_still_resolve_names_and_scopes(self):
        for body, name in (
            ('return typo', 'typo'),
            ('missing = n\n  return n', 'missing'),
            ('return missing(n)?', 'missing'),
            ('temp:Missing := n\n  return n', 'Missing'),
            ('temp:T := n\n  temp:T := n\n  return temp', 'duplicate'),
            ('if true\n    temp:T := n\n  return temp', 'temp'),
            ('for i in 0..1\n    temp:T := n\n  return temp', 'temp'),
        ):
            source = 'pub fn bad<T:integer>(n:T):T\n  ' + body + '\n'
            with self.subTest(body=body), self.assertRaisesRegex(Diagnostic, name):
                request('check', path=PACKET / 'numeric_library.vive', source=source)

    def test_private_name_and_equal_bounds_do_not_unify(self):
        path = PACKET / 'main.vive'
        source = 'import numeric_library as lib\n' + path.read_text().partition('\n')[2]
        source += 'pub fn mixed(x:a.Count y:b.Twin):a.Count => lib.maximum(x, y)?\n'
        with self.assertRaisesRegex(Diagnostic, 'Count.*Twin'):
            request('check', path=path, source=source)
        source = 'import client_b as b\npub fn inspect(x:b.Hidden):word => word(x)\n'
        with self.assertRaisesRegex(Diagnostic, 'Hidden'):
            request('check', path=path, source=source)

    def test_generic_call_can_use_an_imported_checked_helper(self):
        path = PACKET / 'provider-control-adopted.vive'
        source = path.read_text() + '\npub fn caller(x:N):N => deferred(x)?\n'
        for entry in ('run', 'caller'):
            self.assertEqual(run(path, entry, [2], source=source), {'status': 'ok', 'result': 2})

    def test_import_alias_preserves_the_packed_lane_intrinsic(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / 'lane.vive').write_text('module lane\npub fn add<T:integer>(x y:T):T => x\n')
            path = folder / 'client.vive'
            path.write_text('import lane as other\n'
                'fn twice<T:integer>(x:T):T => T(lane.add(word(other.add(x, T.min)?), word(x), 8))\n'
                'pub fn run(x:word):word => twice(x)?\n')
            self.assertEqual(run(path, 'run', [255]), {'status': 'ok', 'result': 254})

    def test_an_imported_body_edit_invalidates_a_client_edit(self):
        with tempfile.TemporaryDirectory() as tmp:
            library, client = (Path(tmp) / name for name in ('numeric_library.vive', 'client_a.vive'))
            for path in (library, client):
                shutil.copyfile(PACKET / path.name, path)
            name = library.name + '::maximum'
            selected = context.inspect(client, 'run_repeat', expand=[name])
            self.assertEqual(selected['functions']['run_repeat']['calls'], [name])
            before = edit.inspect(library, 'maximum')
            self.assertEqual(selected['functions'][name]['body'], before['body'])
            changed = edit.apply(library, 'maximum', before['revision'], '=> min(a, b)')
            self.assertEqual(run(client, 'run_repeat', [1, 2]), {'status': 'ok', 'result': 1})
            with self.assertRaises(edit.EditError) as stale:
                edit.apply(client, 'run_repeat', selected['revision'], '=> b')
            self.assertEqual(stale.exception.code, 'E_STALE')
            edit.apply(library, 'maximum', changed['revision'], before['body'])
            self.assertEqual(run(client, 'run_repeat', [2, 1]), {'status': 'ok', 'result': 2})
