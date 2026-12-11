"""Frozen normal byte scalar contracts; actual provider/native runs separate."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component import test_mutable_bytes as mutable_tests
from surface.tools import context

HERE = Path(__file__).resolve().parents[1] / 'libraries/byte-values'


def interface():
    data = deepcopy(mutable_tests.interface())
    proc = deepcopy(next(p for p in data['procedures'] if p['name'] == 'write_then_refuse'))
    proc['name'] = 'write_zero_error'
    data['procedures'].append(proc)
    return data


class ByteValues(unittest.TestCase):
    setUp = mutable_tests.MutableBytes.setUp

    @classmethod
    def setUpClass(cls):
        cls.apis = json.loads((HERE / 'APIS.json').read_text())['entries']
        cls.refusals = json.loads((HERE / 'REFUSALS.json').read_text())

    @contextmanager
    def checked(self, source=None, *, mutable=False, profile='readonly-bytes', raw_library=False):
        text = source if source is not None else (HERE / ('mutable.vive' if mutable else 'source.vive')).read_text()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'; path.write_text(text)
            if raw_library:
                library = Provider(HERE / 'provider.vive', dict(nominals=[], procedures=[]),
                    experimental_word_outcomes=True, experimental_byte_views=True)
            else:
                library = Provider.for_source(HERE / 'provider.vive', interface(), path.parent) if mutable else None
            yield load(path, library, source_profile=profile)

    def refuses(self, text, code, **options):
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(text, **options): pass
        self.assertEqual(caught.exception.code, code)

    def test_nineteen_independent_APIs_and_exact_access(self):
        self.assertEqual(len(self.apis), 19)
        for mutable in [False, True]:
            with self.checked(mutable=mutable) as value:
                for key, expected in self.apis.items():
                    form, entry = key.split('/')
                    if (form == 'edit') != mutable: continue
                    with self.subTest(entry=key): self.assertEqual(value.api(entry), expected)
                self.assertEqual(value.functions['read']['access'], {'input': 'edit' if mutable else 'view'})

    def test_checked_returns_and_remaining_projection_refusals(self):
        template = self.refusals['template']
        for row in self.refusals['normal'] + self.refusals['additional'][:2]:
            source = template.replace('EXPRESSION', row['expression'])
            if row['id'] in {'F01-raw-index', 'F02-raw-length'}:
                # The declared Byte result now supplies the conversion at the read.
                explicit = template.replace('EXPRESSION', f"Byte({row['expression']})")
                with self.checked(source) as direct, self.checked(explicit) as control:
                    self.assertEqual(export(direct, 'run')[0], export(control, 'run')[0])
                continue
            if row['id'] == 'F09-bool-position': source = source.replace('index:Index', row['parameter'])
            if row['id'] == 'F10-nominal-shadow':
                source = source.replace('pub domain Index=', row['declaration'] + ' pub domain Index=')
                source = source.replace('view input:Bytes', row['parameter'])
            with self.subTest(case=row['id']): self.refuses(source, row['code'])
        readonly_to_edit = ('module bad;pub domain Byte=0..255;'
            'helper(edit input:Bytes)->Byte{return Byte(input[0]);}'
            'pub run(view input:Bytes)->Byte{return helper(input);}')
        self.refuses(readonly_to_edit, 'S_VIEW')
        self.refuses(template.replace('return EXPRESSION;', 'copy:=input; return Byte(input[index]);'), 'S_VIEW')

    def test_raw_internal_byte_authority_grants_no_projection(self):
        template = self.refusals['template']
        for raw in [False, True]:
            for expression in ['Byte(input[index])', 'Byte(input.len)']:
                with self.subTest(raw_library=raw, expression=expression):
                    # Legacy CONTROL may reject at parsing/type admission first;
                    # the internal profile still grants no byte projection.
                    with self.assertRaises(Diagnostic):
                        with self.checked(template.replace('EXPRESSION', expression),
                                          profile='control', raw_library=raw): pass

    def test_shared_ops_keep_exact_carriers_and_checked_child_frames(self):
        for mutable in [False, True]:
            with self.checked(mutable=mutable) as value:
                for route in ['inline', 'shared']:
                    emit = lambda entry: export(value, entry, calls=route)
                    core, mapping = emit('read')
                    self.assertIn(':mutbytes' if mutable else ':bytes', core)
                    self.assertIn('bytes.load ', core); self.assertTrue(mapping)
                    self.assertIn('bytes.len ', emit('length')[0])
                    core, mapping = emit('window')
                    self.assertIn('call surface_', core)
                    self.assertIn('bytes.load ', core)
                    self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))

    def test_snapshot_and_outcome_expectations_remain_independent(self):
        rows = {row['id']: row for row in json.loads((HERE / 'CASES.json').read_text())['normal']}
        self.assertEqual(len(rows), 32)
        self.assertEqual(rows['M03-snapshot-write']['expected']['words'], [1, 7, 9, 9])
        self.assertEqual(rows['M08-error-zero']['expected']['words'], [0, 7, 9, 0])
        self.assertEqual(rows['M06-post-write-trap']['final_bytes'], [16])
        with self.checked(mutable=True) as value:
            self.assertEqual([name for name, _ in value.observation['sums'][value.functions['change']['result']]], ['Refused', 'Changed'])
            self.assertEqual(value.functions['after_store']['result'], {'Result': ['Nibble', 'Code']})
            described = context.describe(value, 'change', dependencies=True)
            self.assertEqual(described['functions']['change']['parameters'][0], ['input', 'Bytes', 'edit'])
            self.assertIn('store_byte', described['functions'])

    def test_scalar_record_len_and_nominal_bytes_keep_ordinary_identity(self):
        source = ('module scalar;pub domain Bytes=0..255;record Pair {len:Bytes;}'
                  'pub run(index:Bytes)->Bytes{p:=Pair(index);return Bytes(p.len);}')
        with self.checked(source) as value:
            self.assertEqual(value.api('run')['profile'], 'scalar-0')
            self.assertNotIn(':span', export(value, 'run')[0])


if __name__ == '__main__': unittest.main()
