"""Source window admission and unchanged control profiles across real phases.

Provider metadata is a component fixture; the guarded cross-layer receiver
separately queries the actual provider and admits emitted Core.
"""
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component.test_byte_source_profile import interface as probe_interface

HERE = Path(__file__).resolve().parents[1]/'libraries/borrowed-bytes/helpers'


def interface():
    def proc(name):
        return dict(name=name, params=[], keyParams=[], orderParams=[], formals=[
            dict(name='input', ty={'kind': 'bytes'}, entry=True, ok=True, err=True),
            dict(name='value', ty={'kind': 'word'}, entry=False, ok=True, err=False)])
    return dict(nominals=[], procedures=[proc('read_first'), proc('read_size')])


def checked(source, *, normal=True, ordering=False):
    data = probe_interface() if ordering else interface()
    if ordering and 'stamp(' in source:
        data['procedures'].append(dict(name='stamp', params=[], keyParams=[], orderParams=[], formals=[
            dict(name='value', ty={'kind':'word'}, entry=True, ok=False, err=False),
            dict(name='result', ty={'kind':'word'}, entry=False, ok=True, err=True)]))
    library = CoreLibrary(HERE/'provider.vive', data,
                          experimental_word_outcomes=True, source_byte_bindings=normal,
                          experimental_byte_views=not normal)
    return Checked(source, library, source_profile=SourceProfile.READONLY_BYTES if normal else SourceProfile.CONTROL)


class HelperWindows(unittest.TestCase):
    def cases(self):
        for name in ('cases.json', 'ordering.json', 'additions.json'):
            yield from json.loads((HERE/name).read_text())['cases']

    def test_frozen_normal_admission_and_both_emission_routes(self):
        for case in self.cases():
            ordering = 'probe(' in case['source']
            with self.subTest(case=case['id']):
                if case['candidate']['status'] == 'rejected':
                    with self.assertRaises(Diagnostic) as error: checked(case['source'], ordering=ordering)
                    self.assertEqual(error.exception.code, case['candidate']['code'])
                    continue
                value = checked(case['source'], ordering=ordering)
                self.assertEqual(value.api('run')['profile'], 'scalar-0-readonly-bytes')
                for storage in ('ordinary', 'temporary', 'lazy'):
                    options = dict(temporary_outputs=storage!='ordinary', lazy_locals=storage=='lazy')
                    for strategy in ('inline', 'shared'):
                        with self.subTest(storage=storage, strategy=strategy):
                            core, mapping = (Emitter(value, **options).program_export('run') if strategy=='inline'
                                             else emit_shared(value, 'run', **options))
                            self.assertTrue(core); self.assertTrue(mapping)

    def test_raw_internal_refusals_remain_exact(self):
        for case in self.cases():
            with self.subTest(case=case['id']):
                ordering = 'probe(' in case['source']
                if case['id'] == 'whole-root-control':
                    self.assertTrue(checked(case['source'], normal=False).api('run'))
                else:
                    with self.assertRaises(Diagnostic) as error: checked(case['source'], normal=False, ordering=ordering)
                    self.assertEqual(error.exception.code, 'S_VIEW')

    def test_unreachable_window_does_not_change_entry_emission(self):
        source = json.loads((HERE/'cases.json').read_text())['cases'][0]['source']
        changed = source+'unused(view input:Bytes)->Reply{return first(input[1..2]);}\n'
        self.assertEqual(Emitter(checked(source)).program_export('run'),
                         Emitter(checked(changed)).program_export('run'))

    def test_declared_bytes_retains_value_identity(self):
        source = json.loads((HERE/'additions.json').read_text())['preservation']['declared_Bytes']['source']
        for value in (Checked(source), checked(source)):
            self.assertEqual(value.api('run')['profile'], 'scalar-0')
            self.assertNotIn(':bytes', Emitter(value).program_export('run')[0])

    def test_custom_export_validation_is_preserved(self):
        source = next(c for c in self.cases() if c['id']=='literal-window')['source']
        value = checked(source)
        core, _ = Emitter(value).program_export('run', export_name='window_entry')
        self.assertIn('proc window_entry ', core)
        with self.assertRaises(ValueError): Emitter(value).program_export('run', export_name='read_first')


if __name__ == '__main__': unittest.main()
