"""Lower frozen byte-window error payloads without confusing preflight refusal."""
from pathlib import Path
import unittest

from surface.compiler.byte_adapters import ByteAdapters
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter, Token
from surface.compiler.shared import emit_shared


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
    library = CoreLibrary(HERE / 'provider.vive', dict(nominals=[], procedures=procedures),
                          experimental_word_outcomes=True, experimental_byte_views=True)
    return Checked(source if source is not None else (HERE / 'source.vive').read_text(), library)


class ByteWindowOutcomes(unittest.TestCase):
    def test_frozen_entries_have_private_helpers_and_bounded_source_maps(self):
        source = checked()
        for entry in ('run', 'ignore'):
            for shared in (False, True):
                for storage in ('ordinary', 'temporary', 'lazy'):
                    with self.subTest(entry=entry, shared=shared, storage=storage):
                        options = dict(temporary_outputs=storage != 'ordinary', lazy_locals=storage == 'lazy')
                        text, mapping = (emit_shared(source, entry, **options) if shared else
                                         Emitter(source, **options).program_export(entry))
                        self.assertEqual(text.count('private proc surface_byte_outcome_'), 1)
                        # The provider receives the helper's named descriptor.
                        provider_call, = [row for row in text.splitlines() if 'call probe ' in row]
                        self.assertNotIn('[', provider_call)
                        self.assertTrue(mapping)
                        self.assertTrue(all(1 <= row['core_line'] <= len(text.splitlines()) for row in mapping))
                        self.assertEqual(source.api()['profile'], 'scalar-0-internal-byte-views')

    def test_whole_root_keeps_its_existing_direct_call(self):
        source = checked((HERE / 'source.vive').read_text().replace('input[first..last]', 'input'))
        for emit in (lambda: Emitter(source).program_export('run'), lambda: emit_shared(source, 'run')):
            text, _ = emit()
            self.assertNotIn('private proc surface_byte_outcome_', text)
            self.assertIn('call probe ', text)

    def test_shared_helpers_reuse_one_adapter_and_avoid_provider_and_export_names(self):
        source = (HERE / 'source.vive').read_text() + '''
one(view input:Bytes,first:N,last:N)->Probe{return probe(last,input[first..last],first);}
two(view input:Bytes,first:N,last:N)->Probe{return probe(last,input[first..last],first);}
pub repeated(view input:Bytes,first:N,last:N)->Bool{
  x:=one(input,first,last);y:=two(input,first,last);return true;
}
'''
        text, _ = emit_shared(checked(source, occupied_name=True), 'repeated', export_name='surface_byte_outcome_2')
        self.assertEqual(text.count('private proc surface_byte_outcome_'), 1)
        self.assertIn('private proc surface_byte_outcome_3 ', text)
        self.assertEqual(text.count('call surface_byte_outcome_3 '), 2)

    def test_adapter_limits_refuse_instead_of_truncating(self):
        source = checked()
        plan = source.externals['probe']
        token = Token('probe', 8, 9)
        adapters = ByteAdapters()
        adapters.bind(plan, ('Err', 'Ok'), token)
        with self.assertRaises(Diagnostic) as error:
            adapters.append([''] * 8192, [])
        self.assertEqual(error.exception.code, 'S_LIMIT')
        # Reuse is allowed at the helper limit; a new representation is not.
        from dataclasses import replace
        for index in range(1, 128):
            adapters.bind(replace(plan, procedure=f'probe{index}'), ('Err', 'Ok'), token)
        self.assertEqual(adapters.bind(plan, ('Err', 'Ok'), token), 'surface_byte_outcome_1')
        with self.assertRaises(Diagnostic) as error:
            adapters.bind(plan, ('Ok', 'Err'), token)
        self.assertEqual(error.exception.code, 'S_LIMIT')


if __name__ == '__main__':
    unittest.main()
