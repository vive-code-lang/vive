"""All-marked count composition; independent runtime histories live beside Source."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.component.test_owner_stack import library

HERE = Path(__file__).parents[1] / 'resources/count-four/scopes'


class CountScopeStack(unittest.TestCase):
    def check_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'
            path.write_text(text)
            return load(path, library())

    def test_compact_four_marker_body_emits_both_call_strategies(self):
        checked = load(HERE / 'program.vive', library())
        self.assertEqual(checked.count_resource_owner_limit, 4)
        explicit = load(HERE / 'explicit-409.vive', library())
        self.assertEqual(checked.api('run'), explicit.api('run'))
        Emitter(checked).program_export('run')
        emit_shared(checked, 'run')

    def test_three_frozen_refusal_neighbors_preserve_their_causes(self):
        rows = json.loads((HERE / 'PACKET.json').read_text())['refusal_neighbors']
        for row in rows:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                load(HERE / row['source'], library())
            expected = 'S_RESOURCE' if row['id'] == 'mixed-marked-unmarked-preserved' else 'S_SCOPE'
            self.assertEqual(caught.exception.code, expected)
            if row['id'] == 'fifth-count-scope-owner':
                self.assertIn('at most 4 marked', caught.exception.message)
            elif row['id'] == 'marked-acquisition-inside-count':
                self.assertIn('inside a loop', caught.exception.message)
            else:
                self.assertIn('at most 1 simultaneous', caught.exception.message)

    def test_informed_propagation_client_keeps_the_public_contract(self):
        checked = load(HERE / 'propagation/program.vive', library())
        explicit = load(HERE / 'explicit-409.vive', library())
        self.assertEqual(checked.api('run'), explicit.api('run'))
        Emitter(checked).program_export('run')
        emit_shared(checked, 'run')

    def test_two_and_three_marked_owners_have_source_only_controls(self):
        prefix = (HERE / 'program.vive').read_text().split('pub run(')[0]
        for count in (2, 3):
            names = 'abc'[:count]
            body = ''.join(f'using keep {name}:=open_{name}();' for name in names)
            body += 'for i in 0..limit {}'
            body += ''.join(f'closed_{name}:=finish({name})?;' for name in reversed(names))
            text = prefix + 'pub run(limit:Count)->Result[Total,Code]{' + body + 'return Ok(0);}'
            with self.subTest(count=count):
                checked = self.check_text(text)
                Emitter(checked).program_export('run')
                emit_shared(checked, 'run')

    def test_unused_unmarked_acquisition_prevents_graph_promotion(self):
        text = (HERE / 'program.vive').read_text() + '''
        unused()->Result[Byte,Code]{
          match open_a(){
            Err(e)=>{return Err(e);}
            Ok(owner)=>{closed:=finish(owner);return Ok(0);}
          }
        }'''
        with self.assertRaises(Diagnostic) as caught:
            self.check_text(text)
        self.assertEqual(caught.exception.code, 'S_SCOPE')
        self.assertIn('one marked acquisition', caught.exception.message)

    def test_another_count_body_cannot_promote_while_only_markers(self):
        text = (HERE / 'program.vive').read_text() + '''
        while_only()->Result[Total,Code]{
          using keep a:=open_a();
          using keep b:=open_b();
          while false {}
          closed_b:=finish(b)?;
          closed_a:=finish(a)?;
          return Ok(0);
        }'''
        with self.assertRaises(Diagnostic) as caught:
            self.check_text(text)
        self.assertEqual(caught.exception.code, 'S_SCOPE')
        self.assertIn('one marked acquisition', caught.exception.message)


if __name__ == '__main__':
    unittest.main()
