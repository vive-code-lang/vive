"""Definite expression contexts and unknown argument contexts stay distinct."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic,Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

HERE=Path(__file__).resolve().parents[1]/'inference/contexts'


class InferenceContexts(unittest.TestCase):
    def test_isolated_entries_cannot_borrow_another_public_calls_inference(self):
        root=HERE/'isolated'
        for entry in json.loads((root/'cases.json').read_text())['entries']:
            with self.subTest(source=entry['source']):
                checked=load(root/entry['source'])
                self.assertEqual(sum(fn.public for fn in checked.functions.values()),1)
                self.assertEqual(checked.functions['Value'].parameter_types[0].root().name,checked.sums['shapes.Report'])
                Emitter(checked).program_export(entry['entry']);emit_shared(checked,entry['entry'])

    def test_frozen_contexts_resolve_outcome_inputs_and_emit_both_paths(self):
        for entry in json.loads((HERE/'cases.json').read_text())['entries']:
            with self.subTest(source=entry['source'],entry=entry['entry']):
                checked=load(HERE/entry['source'])
                self.assertEqual(checked.functions['Value'].parameter_types[0].root().name,checked.sums['shapes.Report'])
                Emitter(checked).program_export(entry['entry']);emit_shared(checked,entry['entry'])

    def test_helper_rename_preserves_inferred_contracts(self):
        for name in ('scalar.vive','boxed.vive','propagated.vive'):
            with self.subTest(source=name),tempfile.TemporaryDirectory() as directory:
                root=Path(directory);shutil.copy(HERE/'shapes.vive',root/'shapes.vive')
                text=(HERE/name).read_text().replace('Value(report)','convert(report)').replace('Value(s.make(', 'convert(s.make(')
                path=root/name;path.write_text(text);changed=load(path);original=load(HERE/name)
                self.assertEqual(original.api(),changed.api())
                self.assertEqual(original.functions['Value'].parameter_types[0].root().name,changed.functions['convert'].parameter_types[0].root().name)

    def test_unknown_argument_does_not_choose_a_different_sum_helper(self):
        for name in ('unknown.vive','unknown_reversed.vive'):
            with self.subTest(source=name),tempfile.TemporaryDirectory() as directory:
                root=Path(directory);shutil.copy(HERE/'shapes.vive',root/'shapes.vive')
                text=(HERE/name).read_text().replace('Value(report:s.Report) -> s.N','Value(report:s.Report) -> s.Box')
                text=text.replace('Value(n) => { return n; }','Value(n) => { return Boxed(n); }').replace('Empty => { return 0; }','Empty => { return Boxed(0); }')
                path=root/name;path.write_text(text);checked=load(path)
                self.assertEqual(checked.functions['work'].parameter_types[0].root().name,'shapes.N')
                self.assertEqual(checked.functions['accept'].parameter_types[0].root().name,checked.sums['shapes.Report'])
                self.assertEqual(checked.calls['work'],{'accept'})

    def test_bare_constructor_without_a_contract_still_refuses(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);shutil.copy(HERE/'shapes.vive',root/'shapes.vive')
            path=root/'entry.vive';path.write_text('module client; import shapes as s; pub run(n:s.N)->s.Box{saved:=Boxed(n);return saved;}')
            with self.assertRaises(Diagnostic) as caught:load(path)
            self.assertEqual(caught.exception.code,'S_INFERENCE')


if __name__=='__main__':unittest.main()
