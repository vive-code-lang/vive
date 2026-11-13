"""Direct byte stores keep exact capabilities and independent scalar contracts."""
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'libraries/byte-stores'


class ByteStores(unittest.TestCase):
    def source(self, text):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'source.vive'
            source.write_text(text)
            return load(source)

    def test_frozen_source_and_both_routes_use_checked_stores(self):
        checked = load(HERE / 'source.vive')
        for entry in ('put', 'literal', 'snapshot', 'partial', 'narrow',
                      'window', 'ordered', 'index_guard', 'fill'):
            for shared in (False, True):
                text, mapping = (emit_shared(checked, entry) if shared else
                                 Emitter(checked).program_export(entry))
                self.assertIn('bytes.store ', text)
                self.assertIn(' else ', text)
                self.assertTrue(mapping)

    def test_public_API_matches_preexisting_no_store_control(self):
        checked = load(HERE / 'source.vive')
        control = self.source('module byte_stores; pub domain Index=0..18446744073709551615; '
            'pub domain Byte=0..255; pub domain Wide=0..18446744073709551615; '
            'pub put(edit input:Bytes,index:Index,value:Wide)->Byte {return Byte(0);}')
        self.assertEqual(checked.api('put'), control.api('put'))

    def test_readonly_word_nominal_and_scalar_places_cannot_write(self):
        programs = [
            'pub f(view input:Bytes)->N {input[0]=7;return N(0);}',
            'pub f(view input:Words)->N {input[0]=7;return N(0);}',
            'pub domain Bytes=0..255; pub f(input:Bytes)->N {input[0]=7;return N(0);}',
            'pub f(input:N)->N {input[0]=7;return N(0);}',
        ]
        for program in programs:
            with self.subTest(program=program), self.assertRaises(Diagnostic) as error:
                self.source('module deny; pub domain N=0..255; ' + program)
            self.assertEqual(error.exception.code, 'S_VIEW')

    def test_position_and_RHS_require_numeric_domains(self):
        for position, value in [('false', '7'), ('0', 'true')]:
            with self.subTest(position=position, value=value), self.assertRaises(Diagnostic) as error:
                self.source('module deny; pub domain N=0..255; '
                    f'pub f(edit input:Bytes)->N {{input[{position}]={value};return N(0);}}')
            self.assertEqual(error.exception.code, 'S_TYPE')

    def test_unresolved_RHS_does_not_invent_a_numeric_domain(self):
        with self.assertRaises(Diagnostic) as error:
            self.source('module deny; pub domain N=0..255; '
                'pub f(edit input:Bytes)->N {input[0]=1+2;return N(0);}')
        self.assertEqual(error.exception.code, 'S_INFERENCE')

    def test_literal_transport_limits_do_not_silently_truncate(self):
        for position, value in [('18446744073709551616', '7'), ('0', '256')]:
            with self.subTest(position=position, value=value), self.assertRaises(Diagnostic) as error:
                self.source('module deny; pub domain N=0..255; '
                    f'pub f(edit input:Bytes)->N {{input[{position}]={value};return N(0);}}')
            self.assertEqual(error.exception.code, 'S_CONSTANT')


if __name__ == '__main__':
    unittest.main()
