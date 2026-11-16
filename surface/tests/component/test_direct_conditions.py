"""Statement comparisons branch without changing ordinary Boolean value lowering."""
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

HERE=Path(__file__).resolve().parents[1]/'control-flow/direct-conditions'


class DirectConditions(unittest.TestCase):
    def test_checked_frozen_conditions_emit_without_comparison_Bool_joins(self):
        checked=load(HERE/'source.vive')
        for entry,instruction in [('equal','eq'),('unequal','eq'),('less','lt'),('at_most','le'),
                                  ('greater','lt'),('at_least','le')]:
            for shared in (False,True):
                with self.subTest(entry=entry,shared=shared):
                    text,_=emit_shared(checked,entry) if shared else Emitter(checked).program_export(entry)
                    # Entry/result guards may contain comparisons. A direct
                    # conditional needs at most two return jumps and the empty else join.
                    self.assertIn(instruction+' ',text)
                    self.assertLessEqual(text.count('jump '),3)

    def test_ordinary_comparison_values_remain_materialized(self):
        with tempfile.TemporaryDirectory() as directory:
            source=Path(directory)/'value.vive'
            source.write_text('module value; pub domain N=0..255; '
                'pub less(a:N,b:N)->Bool {value:=a<b;return value;}')
            checked=load(source)
            text,_=Emitter(checked).program_export('less')
            # A materialized comparison can be branchless. Its selected word
            # must still encode the complete Boolean value, independently of
            # how many control-flow joins the emitter chooses.
            self.assertRegex(text, r'(?m)^  select\.lt \w+ \w+ \w+ 1 0$')

    def test_all_public_APIs_are_exact_prechange_contracts(self):
        # No store, loop or condition appears in this control. Body changes
        # must not alter the closed public callable contracts.
        actual=load(HERE/'source.vive')
        with tempfile.TemporaryDirectory() as directory:
            source=Path(directory)/'control.vive'
            text=(HERE/'source.vive').read_text()
            start=text.index('pub walk(');end=text.index('\npub partial(',start)
            text=text[:start]+'pub walk(edit input:Bytes,n:N)->N {return n;}'+text[end:]
            source.write_text(text)
            self.assertEqual(actual.api('walk'),load(source).api('walk'))


if __name__=='__main__':
    unittest.main()
