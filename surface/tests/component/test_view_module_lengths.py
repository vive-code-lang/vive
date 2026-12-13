"""Imported readers resolve a view's length on the local place."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from surface.tools.native_frontend import Diagnostic, request


class ViewModuleLengths(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.library = root / 'library.vive'
        self.client = root / 'client.vive'

    def link(self, family='bytes', field='input.len', body=None):
        mode = 'edit' if family == 'mutbytes' else 'view'
        argument = 'edit input' if family == 'mutbytes' else 'input'
        self.library.write_text('pub domain N = 0..=255\npub domain Bytes = 0..=255\n'
                                f'pub fn size({mode} input:{family}):N => N({field})\n')
        ty = 'lib.Bytes' if family == 'Bytes' else family
        entry = body or f'pub fn size({mode} input:{ty}):lib.N => lib.size({argument})?'
        self.client.write_text(f'import "library.vive" as lib\n{entry}\n')

    def observe(self, actual):
        return request('run', path=self.client, entry='size', inputs=[actual])['observation']

    def test_lengths_preserve_elements_and_the_imported_result_domain(self):
        for kind, actual, count in [('bytes', 'hex:000203', 3), ('mutbytes', 'hex:0405', 2),
                                    ('span', 'span:1,2,3,4', 4)]:
            with self.subTest(kind=kind):
                self.link(kind)
                result = self.observe(actual)
                self.assertEqual((result['status'], result['result']), ('ok', count))
        self.link()
        self.assertEqual(self.observe('hex:' + '00' * 256)['status'], 'err')

    def test_only_a_view_place_has_length(self):
        self.link('Bytes', 'input')
        self.assertEqual(self.observe(19)['result'], 19)
        for family, field, reason in [('bytes', 'input.capacity', 'ref.field'),
                                      ('bytes', 'missing.len', r"unknown place 'missing\.len'"),
                                      ('Bytes', 'input.len', 'ref.field')]:
            with self.subTest(family=family, field=field):
                self.link(family, field)
                with self.assertRaisesRegex(Diagnostic, reason):
                    request('check', path=self.client)

    def test_import_alias_is_a_value_only_when_also_bound_locally(self):
        self.link(body='pub fn size(lib:bytes):lib.N => lib.N(lib.len)')
        self.assertEqual(self.observe('hex:0910')['result'], 2)
        self.link(body='pub fn size(input:bytes):lib.N => lib.N(lib.len)')
        with self.assertRaisesRegex(Diagnostic, r"unknown place 'lib\.len'"):
            request('check', path=self.client)
