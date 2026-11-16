"""Post-join scalar flow reuses ordinary checking without extending task lifetime."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export
from surface.tests.task_dispatch import worker_headers

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/joined-control'


class JoinedControl(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET/'source.vive').read_text()

    def checked(self, source=None):
        return check(self.source if source is None else source,
                       source_profile='readonly-bytes')

    def test_structured_tail_keeps_the_closed_task_contract_in_both_modes(self):
        model = self.checked()
        self.assertEqual(model.api('run')['functions']['run']['effects'], ['spawn'])
        for emit in (lambda: export(model, 'run'), lambda: export(model, 'run', calls="shared")):
            core, _ = emit()
            self.assertEqual(sum(line.strip().startswith('parallel ') for line in core.splitlines()),1)
            self.assertEqual(len(set(worker_headers(core))),2)

    def test_both_terminal_branches_need_no_synthetic_final_return(self):
        start = self.source.index('        if mode == 0')
        source = self.source[:start] + """        if foreground < background {
            return Ok(background);
        } else { return Ok(foreground); }
    }
}
"""
        self.checked(source)

    def test_fallthrough_path_still_requires_return(self):
        source = self.source.replace('return Ok(Wide(checked));','last := Wide(checked);')
        with self.assertRaises(Diagnostic) as caught: self.checked(source)
        self.assertEqual(caught.exception.code,'S_RETURN')

    def test_nested_observation_use_is_refused_after_await(self):
        source = self.source.replace('if i == 1 { continue; }','if i == 1 { again := await child; continue; }')
        with self.assertRaises(Diagnostic) as caught: self.checked(source)
        self.assertEqual(caught.exception.code,'S_SCOPE')

    def test_nested_new_spawn_does_not_acquire_another_launch_gate(self):
        source = self.source.replace('if i == 1 { continue; }','if i == 1 { later := (spawn jobs { return right(m,seed); })?; continue; }')
        with self.assertRaises(Diagnostic) as caught: self.checked(source)
        self.assertEqual(caught.exception.code,'S_SCOPE')

    def test_effectful_scalar_tail_helper_is_refused_transitively(self):
        source = self.source.replace('total := foreground+background;', 'total := relay(foreground,background);')
        source += '\nrelay(a:Wide,b:Wide)->Wide { return effect(a,b); }\neffect(a:Wide,b:Wide)->Wide !{spawn} { return a+b; }\n'
        with self.assertRaises(Diagnostic) as caught: self.checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')

    def test_break_outside_loop_remains_invalid_after_join(self):
        source = self.source.replace('total := foreground+background;', 'break; total := foreground+background;')
        with self.assertRaises(Diagnostic) as caught: self.checked(source)
        self.assertEqual(caught.exception.code,'S_CONTROL')
