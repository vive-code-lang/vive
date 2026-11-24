"""Immutable descriptor sharing is distinct from scalar capture snapshots."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/readonly-byte-workers'


class ReadonlyByteWorkers(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET / 'source.vive').read_text()

    def checked(self, source=None):
        return check(self.source if source is None else source,
                       source_profile='readonly-bytes')

    def test_same_descriptor_and_distinct_scalar_captures_in_both_modes(self):
        model = self.checked()
        for emit in (lambda: export(model, 'run'),
                     lambda: export(model, 'run', calls="shared")):
            core, _ = emit()
            dispatch, = [s.strip() for s in core.splitlines() if s.strip().startswith('parallel ')]
            arms = [s.split() for s in dispatch[9:].split(' -> ')[0].split(' | ')]
            self.assertEqual(arms[0][1], arms[1][1])
            self.assertNotEqual(arms[0][2], arms[1][2])
            self.assertEqual(arms[0][0], arms[1][0])
            workers = [line for line in core.splitlines()
                       if line.startswith(f'private proc {arms[0][0]} ')]
            self.assertEqual(len(workers), 1)  # Same helper, two actual invocations.
            self.assertIn(':bytes ', workers[0])
            self.assertIn('bytes.load ', core)

    def test_forward_declared_reader_and_transitive_pure_reader(self):
        header, rest = self.source.split('read(view', 1)
        reader, parent = ('read(view' + rest).split('pub run', 1)
        self.checked(header + 'pub run' + parent + reader)
        self.checked(self.source.replace('return Value(input[index]);',
            'return leaf(input,index);') + '\nleaf(view input:Bytes,index:Index)->Value { return Value(input[index]); }')

    def test_length_literal_and_postjoin_reads_use_typed_projections(self):
        for expression in ('Value(input.len)', 'Value(input[0])'):
            self.checked(self.source.replace('Value(input[index])', expression))
        self.checked(self.source.replace('Value(Tiny(guard))', 'Value(input[guard])'))

    def test_edit_root_downgrade_is_not_readonly_task_authority(self):
        source = self.source.replace('pub run(view input:', 'pub run(edit input:')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_edit_reader_and_call_local_window_remain_excluded(self):
        for source in (self.source.replace('read(view input:', 'read(edit input:'),
                       self.source.replace('read(input,m)', 'read(input[0..1],m)')):
            with self.subTest(source=source), self.assertRaises(Diagnostic):
                self.checked(source)

    def test_word_span_uses_its_separate_checked_frame(self):
        core, _ = export(self.checked(self.source.replace('Bytes', 'Words')), 'run', calls="shared")
        blocks = core.split('end\n')
        entry, = (b for b in blocks if b.startswith('proc surface_export '))
        loan_frame, = (b for b in blocks if 'span.open ' in b)
        dispatch, = (b for b in blocks if 'parallel ' in b)
        self.assertIn(f'call {loan_frame.split()[2]} ', entry)
        self.assertIn(f'call {dispatch.split()[2]} ', loan_frame)
        self.assertEqual(loan_frame.count('span.open '), 2)

    def test_task_workers_reject_distinct_readonly_roots(self):
        source = self.source.replace('pub run(view input:Bytes,',
                                     'pub run(view input:Bytes,view other:Bytes,')
        second_arm = source.replace('read(input,m)', 'read(other,m)')
        same_arm = source.replace('read(input,m)', 'read_both(input,other,m)') + '''
read_both(view input:Bytes,view other:Bytes,index:Index)->Value {
    return Value(input[index]) + Value(other[index]);
}
'''
        mixed = same_arm.replace('other:Bytes', 'other:Words').replace('read(input,n)', 'read_both(input,other,n)')
        for label, changed in (('one Bytes per arm', second_arm), ('two Bytes in one arm', same_arm),
                               ('Bytes and Words in both arms', mixed)):
            with self.subTest(label=label):
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(changed)
                self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
                self.assertIn('task workers require one exact incoming readonly root', caught.exception.message)

    def test_one_sided_bytes_capture_keeps_ordinary_dispatch(self):
        source = self.source.replace('foreground := read(input,n);', 'foreground := scalar(n);')
        source += '\nscalar(index:Index)->Value { return Value(index); }\n'
        model = self.checked(source)
        for calls in ('inline', 'shared'):
            with self.subTest(calls=calls):
                core, _ = export(model, 'run', calls=calls)
                self.assertEqual(sum(line.strip().startswith('parallel ') for line in core.splitlines()), 1)

    def test_stored_view_is_not_admitted(self):
        source = self.source.replace('return Value(input[index]);',
            'saved := input; return Value(input[index]);')
        with self.assertRaises(Diagnostic):
            self.checked(source)

    def test_normal_profile_does_not_enable_control_byte_capabilities(self):
        with self.assertRaises(Diagnostic):
            check(self.source)

    def test_declared_reader_effect_is_not_erased_by_readonly_access(self):
        source = self.source.replace('index:Index)->Value {', 'index:Index)->Value !{spawn} {')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
