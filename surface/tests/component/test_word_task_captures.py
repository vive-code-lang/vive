"""Words use checked nested views, never the incoming Bytes duplication rule."""
import json
from pathlib import Path
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared
from surface.compiler.profiles import SourceProfile

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/word-captures'


class WordTaskCaptures(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET / 'source.vive').read_text()

    def checked(self, source=None):
        return Checked(self.source if source is None else source,
                       source_profile=SourceProfile.READONLY_BYTES)

    def test_both_call_modes_use_distinct_incoming_spans_and_status_gate(self):
        model = self.checked()
        for emit in (lambda: Emitter(model).program_export('run'),
                     lambda: emit_shared(model, 'run')):
            core, _ = emit()
            self.assertEqual(core.count('  span.open '), 2)
            dispatch, = [s.strip() for s in core.splitlines() if s.strip().startswith('parallel ')]
            arms = [s.split() for s in dispatch[9:].split(' -> ')[0].split(' | ')]
            self.assertEqual((arms[0][1], arms[1][1]), ('left', 'right'))
            self.assertNotEqual(arms[0][2], arms[1][2])
            for status in range(5):
                self.assertIn(f'set status {status}', core)
            self.assertIn('surface_task_frame_', core)

    def test_frozen_access_and_effect_refusals(self):
        for case in json.loads((PACKET/'CASES.json').read_text())['static_controls']:
            source = self.source.replace(case['old'], case['new']) + case.get('append', '')
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic):
                self.checked(source)

    def test_both_computations_must_lend_the_same_incoming_root(self):
        source = self.source.replace('foreground := read(input,n);', 'foreground := scalar(n);')
        source += '\nscalar(n:Index)->Value { return Value(n); }'
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_numeric_domain_named_words_stays_scalar(self):
        source = '''module shadow; pub domain Words=0..63; pub domain Launch=0..0;
left(x:Words)->Words { return x; }
pub run(n:Words,m:Words)->Result[Words,Launch] !{spawn} {
 scope jobs {
  child := (spawn jobs { return left(m); })?;
  foreground := left(n); background := await child;
  return Ok(foreground+background);
 }
}'''
        core, _ = emit_shared(self.checked(source), 'run')
        self.assertNotIn(':span', core)
        self.assertNotIn('span.open', core)

    def test_length_and_literal_index_keep_explicit_domain_projection(self):
        for expression in ('Value(input.len)', 'Value(input[0])'):
            self.checked(self.source.replace('Value(input[index])', expression))

    def test_word_frames_count_against_shared_task_helper_budget(self):
        # 127 legal Source functions: thirty word scopes followed by twelve
        # scalar scopes. Generated frame procedures must not disappear from
        # accounting when the later scalar workers are added.
        source = ['module budget; pub domain N=0..3; pub domain L=0..0;']
        for i in range(42):
            view = 'view data:Words,' if i < 30 else ''
            args = 'data,n' if i < 30 else 'n'
            for arm in ('l', 'r'):
                source.append(f'{arm}{i}({view}n:N)->N {{ return n; }}')
            source.append(f'f{i:02}({view}n:N)->Result[N,L] !{{spawn}} {{ scope jobs {{ '
                f'c := (spawn jobs {{ return r{i}({args}); }})?; '
                f'a := l{i}({args}); b := await c; return Ok(a); }} }}')
        source.append('pub main(view data:Words,n:N)->Result[N,L] !{spawn} {')
        source.extend(f'x{i} := f{i:02}('+('data,n' if i < 30 else 'n')+')?;' for i in range(42))
        source.append('return Ok(x41); }')
        model = self.checked('\n'.join(source))
        self.assertEqual(len(model.functions), 127)
        with self.assertRaises(Diagnostic) as caught:
            emit_shared(model, 'main')
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        self.assertIn('worker/frame budget', caught.exception.message)
