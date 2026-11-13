"""Full numeric count domains retain all unrelated admission requirements."""
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.compiler.profiles import SourceProfile

HERE=Path(__file__).resolve().parents[1]/'count-iteration/full-word'


class FullWordCounts(unittest.TestCase):
    def test_frozen_full_domains_emit_in_both_routes(self):
        checked=load(HERE/'source.vive')
        for entry in ('first','short','capture','keep_going','partial','narrow','endpoint','literal','zero'):
            for shared in (False,True):
                text,mapping=emit_shared(checked,entry) if shared else Emitter(checked).program_export(entry)
                self.assertIn('add ',text)
                self.assertTrue(mapping)

    def test_nonzero_index_write_escape_and_missing_default_stay_refused(self):
        programs=[
            ('S_TYPE','pub domain N=1..18446744073709551615; pub f(n:N)->N {for i in 0..n {return i;}return n;}'),
            ('S_CONTROL','pub domain N=0..18446744073709551615; pub f(n:N)->N {for i in 0..n {i=0;}return n;}'),
            ('S_NAME','pub domain N=0..18446744073709551615; pub f(n:N)->N {for i in 0..n {}return i;}'),
            ('S_INFERENCE','pub domain N=0..18446744073709551615; pub f(n:N)->N {for i in 0..3 {}return n;}'),
        ]
        for code,program in programs:
            with self.subTest(code=code), tempfile.TemporaryDirectory() as directory:
                source=Path(directory)/'source.vive';source.write_text('module limits; '+program)
                with self.assertRaises(Diagnostic) as error:load(source)
                self.assertEqual(error.exception.code,code)

    def test_existing_32_bit_domain_and_raw_refusals_remain(self):
        with tempfile.TemporaryDirectory() as directory:
            source=Path(directory)/'source.vive'
            source.write_text('module old; pub domain N=0..4294967295; '
                'pub f(n:N)->N {for i in 0..n {return i;}return n;}')
            self.assertEqual(load(source).api('f')['profile'],'scalar-0')
            with self.assertRaises(Diagnostic):load(source,source_profile=SourceProfile.CONTROL)


if __name__=='__main__':unittest.main()
