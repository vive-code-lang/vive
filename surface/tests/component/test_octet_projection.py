"""Preserve new Core type metadata without accidental Surface widening."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, check
from surface.tools.core_declarations import select_declarations, validate_interface

PROVIDER = Path(__file__).resolve().parents[1]/'libraries/octet-projection/provider.vive'


class OctetProjection(unittest.TestCase):
    def test_selection_preserves_octet_and_nested_view_types(self):
        types = [{'kind': 'u8'}, {'kind': 'slice', 'element': {'kind': 'u8'}}]
        procedures = [dict(name=name, params=[], keyParams=[], orderParams=[], formals=[
            dict(name='value', ty=kind, entry=True, ok=True, err=True, loanFrom=None)])
            for name, kind in zip(('byte_identity', 'byte_view'), types)]
        interface = dict(procedures=procedures, nominals=[])
        self.assertIs(validate_interface(interface), interface)
        library = Provider.for_source(PROVIDER, interface)
        for proc, kind in zip(procedures, types):
            selected = select_declarations(interface, [proc['name']])
            self.assertEqual(selected['procedures'], [proc])
            self.assertEqual(selected['procedures'][0]['formals'][0]['ty'], kind)
            source = f"""module octet_control;
domain Unit=0..0;
{proc['name']}(value:Unit)->Result[Unit,Unit];
pub run(value:Unit)->Result[Unit,Unit] {{ return {proc['name']}(value); }}
"""
            with self.assertRaises(Diagnostic) as caught:
                check(source, library, source_profile='readonly-bytes')
            self.assertEqual(caught.exception.code, 'S_LIBRARY')


if __name__ == '__main__': unittest.main()
