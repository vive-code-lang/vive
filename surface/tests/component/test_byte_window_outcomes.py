"""Lower frozen byte-window error payloads without confusing preflight refusal."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export


HERE = Path(__file__).parents[1] / 'libraries/borrowed-bytes/window-outcomes'


def checked(source=None, *, occupied_name=False):
    def formal(name, kind, entry, ok, err):
        return dict(name=name, ty={'kind': kind}, entry=entry, ok=ok, err=err)
    proc = dict(name='probe', params=[], keyParams=[], orderParams=[], formals=[
        formal('input', 'bytes', True, True, True),
        formal('first', 'word', True, False, False),
        formal('last', 'word', True, False, False),
        formal('value', 'word', False, True, True)])
    procedures = [proc]
    if occupied_name:
        procedures.append({**proc, 'name': 'surface_byte_outcome_1'})
    library = Provider(HERE / 'provider.vive', dict(nominals=[], procedures=procedures),
                          experimental_word_outcomes=True, experimental_byte_views=True)
    return check(source if source is not None else (HERE / 'source.vive').read_text(), library,
                 source_profile='scalar-0/internal-byte-views')


class ByteWindowOutcomes(unittest.TestCase):
    def test_frozen_entries_keep_window_refusal_separate_from_provider_outcomes(self):
        source = checked()
        for entry in ('run', 'ignore'):
            for shared in (False, True):
                for storage in ('ordinary', 'temporary', 'lazy'):
                    with self.subTest(entry=entry, shared=shared, storage=storage):
                        options = dict(temporary_outputs=storage != 'ordinary', lazy_locals=storage == 'lazy')
                        text, mapping = export(source, entry, calls='shared' if shared else 'inline', **options)
                        lines = [line.split() for line in text.splitlines()]
                        window, = [row for row in lines if row and row[0] == 'bytes.window']
                        call, = [row for row in lines if row[:2] == ['call', 'probe']]
                        child, parent = window[1:3]
                        self.assertEqual(call[2], child)
                        self.assertNotEqual(child, parent)
                        self.assertLess(lines.index(window), lines.index(call))
                        self.assertNotIn(window[-1], call[-2:])
                        self.assertEqual(lines.count(['drop', child]), 2)
                        self.assertNotIn(['drop', parent], lines)
                        self.assertTrue(mapping)
                        self.assertTrue(all(1 <= row['core_line'] <= len(text.splitlines()) for row in mapping))
                        self.assertEqual(source.api()['profile'], 'scalar-0-internal-byte-views')

    def test_window_refusal_does_not_read_an_uninitialized_provider_payload(self):
        program = checked()
        vive = HERE.parents[4] / 'core/.lake/build/bin/vive'
        with tempfile.TemporaryDirectory() as directory:
            generated = Path(directory).resolve() / 'generated.vive'
            for entry in ('run', 'ignore'):
                with self.subTest(entry=entry):
                    core, _ = program.generate('emit-core-export', entry=entry, outputDir=generated.parent)
                    generated.write_text(core)
                    admission = subprocess.run([vive, 'check', generated], text=True, capture_output=True)
                    self.assertEqual(admission.returncode, 0, admission.stderr)

    def test_whole_root_keeps_its_existing_direct_call(self):
        source = checked((HERE / 'source.vive').read_text().replace('input[first..last]', 'input'))
        for calls in ('inline', 'shared'):
            text, _ = export(source, 'run', calls=calls)
            self.assertNotIn('bytes.window ', text)
            self.assertIn('call probe ', text)

    def test_shared_helpers_keep_distinct_provider_and_export_bindings(self):
        source = (HERE / 'source.vive').read_text() + '''
one(view input:Bytes,first:N,last:N)->Probe{return probe(last,input[first..last],first);}
two(view input:Bytes,first:N,last:N)->Probe{return probe(last,input[first..last],first);}
pub repeated(view input:Bytes,first:N,last:N)->Bool{
  x:=one(input,first,last);y:=two(input,first,last);return true;
}
'''
        text, _ = export(checked(source, occupied_name=True), 'repeated', calls='shared', export_name='surface_byte_outcome_2')
        declarations = [line.split('proc ', 1)[1].split()[0] for line in text.splitlines()
                        if line.startswith(('proc ', 'private proc '))]
        self.assertEqual(len(set(declarations)), len(declarations))
        self.assertIn('surface_byte_outcome_2', declarations)
        self.assertNotIn('surface_byte_outcome_1', declarations)
        calls = [line.split() for line in text.splitlines() if line.strip().startswith('call ')]
        self.assertEqual(sum(c[1] == 'probe' for c in calls), 2)
        self.assertTrue(all(c[1] in {*declarations, 'probe'} for c in calls))

    def test_oversized_shared_call_graph_reports_the_limit_without_truncated_output(self):
        signature = '(view input:Bytes,first:N,last:N)'
        def shared_program(count):
            source = (HERE / 'source.vive').read_text()
            for i in reversed(range(count)):
                children = [child for child in (2*i+1, 2*i+2) if child < count]
                calls = ''.join(f'x{child}:=helper{child}(input,first,last);' for child in children)
                if not calls:
                    calls = 'x:=probe(last,input[first..last],first);'
                source += f'\nhelper{i}{signature}->Bool{{{calls}return true;}}'
            return checked(source + f'\npub all{signature}->Bool{{return helper0(input,first,last);}}')
        core, _ = export(shared_program(126), 'all', calls='shared')
        self.assertIn('call probe ', core)
        with self.assertRaises(Diagnostic) as error:
            export(shared_program(128), 'all', calls='shared')
        self.assertEqual(error.exception.code, 'S_LIMIT')
        self.assertIn('procedure', error.exception.message)


if __name__ == '__main__':
    unittest.main()
