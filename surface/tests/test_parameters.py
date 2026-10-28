"""Private outcome contracts, independent refusals and public API isolation."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.frontend import Checked, Diagnostic, Emitter, compile_source
from compiler.shared import emit_shared

HERE = Path(__file__).parent / 'parameters'
PREFIX = 'module t; domain N=0..3; '


class OutcomeParameters(unittest.TestCase):
    def test_frozen_rejections(self):
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            if case['id'] in ('public-result-parameter', 'public-sum-parameter'):
                # Explicitly promoted, with independent public-outcomes ABI cases.
                checked = Checked(case['source'])
                Emitter(checked).program_export('run'); emit_shared(checked, 'run')
                continue
            if case['id'] == 'unresolved-private-outcome':
                continue  # Exact call-site outcome facts now resolve this old source.
            with self.subTest(case=case['id']):
                with self.assertRaises(Diagnostic) as caught:
                    Checked(case['source'])
                self.assertEqual(caught.exception.code, case['diagnostic'])
                self.assertGreater(caught.exception.token.column, 0)

    def test_historical_closed_outcome_input_is_now_inferred(self):
        case = next(c for c in json.loads((HERE/'rejections.json').read_text())['cases']
                    if c['id'] == 'unresolved-private-outcome')
        checked = Checked(case['source'])
        self.assertEqual(str(checked.functions['helper'].parameter_types[0].root().name), 'Result[N,N]')
        Emitter(checked).program_export('run')
        emit_shared(checked, 'run')

    def test_private_contracts_do_not_expand_public_api(self):
        direct = Checked(PREFIX + 'pub run(n:N)->N{return n;}')
        helper = Checked(PREFIX + '''
          sum Private { Ready(N), Empty }
          unwrap(value:Private)->N {
            match value { Ready(n)=>{return n;} Empty=>{return 0;} }
          }
          pub run(n:N)->N{return unwrap(Ready(n));}
        ''')
        self.assertEqual(direct.api('run'), helper.api('run'))
        self.assertNotIn('Private', helper.api('run').get('sums', {}))

    def test_explicit_outcomes_coexist_with_scalar_inference(self):
        source = PREFIX + '''
          add(value:Result[N,N], n)->N {
            match value { Ok(v)=>{return v+n;} Err(_)=>{return n;} }
          }
          pub run(n:N)->N{return add(Ok(0),n);}
        '''
        checked = Checked(source)
        self.assertEqual(checked.functions['add'].parameter_types[1].root().name, 'N')
        Emitter(checked).program_export('run')
        emit_shared(checked, 'run')
        compile_source(source, 'run', [2])

    def test_outcomes_still_reject_custody_modes_and_bad_payloads(self):
        for source, code in [
            ('f(edit r:Result[N,N])->N{return 0;}', 'S_UNSUPPORTED'),
            ('f(take r:Result[N,N])->N{return 0;}', 'S_UNSUPPORTED'),
            ('f(r:Result[N,Missing])->N{return 0;}', 'S_TYPE'),
            ('f(r:Result[N,N])->N{return 0;} pub g()->N{return f(Ok(true));}', 'S_TYPE'),
            ('f(r:Result[N,N])->N{return 0;} pub g()->N{return f(Err(4));}', 'S_CONSTANT'),
            ('f(r:Result[N,N])->N{return 0;} pub g()->N{return f(0);}', 'S_RESULT'),
        ]:
            with self.subTest(source=source):
                with self.assertRaises(Diagnostic) as caught:
                    Checked(PREFIX + source)
                self.assertEqual(caught.exception.code, code)

    def test_each_frozen_entry_lowers_in_both_strategies(self):
        checked = Checked((HERE/'program.vive').read_text())
        for name, fn in checked.functions.items():
            if fn.public:
                Emitter(checked).program_export(name)
                emit_shared(checked, name)
        compile_source((HERE/'program.vive').read_text(), 'project', [2,1,2])


if __name__ == '__main__':
    unittest.main()
