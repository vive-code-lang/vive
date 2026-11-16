"""Original Source export bounds survive native/link visibility normalization."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load

PACKET=Path(__file__).resolve().parents[1]/'effects/imported-bounds'
CASES=json.loads((PACKET/'CASES.json').read_text())['cases']

class ImportedEffectBounds(unittest.TestCase):
    def case(self,index):
        case=CASES[index]
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            for file in ('lib.vive','entry.vive'):(root/file).write_bytes((PACKET/file).read_bytes())
            for patch in case['patches']:
                path=root/patch['path'];text=path.read_text()
                if 'append' in patch:text+=patch['append']
                else:
                    self.assertEqual(text.count(patch['old']),1)
                    text=text.replace(patch['old'],patch['new'])
                path.write_text(text)
            for check in case['checks']:
                with self.subTest(case=case['id'],file=check['source']):
                    if check['expected']['exit']==0:load(root/check['source'])
                    else:
                        with self.assertRaises(Diagnostic) as caught:load(root/check['source'])
                        self.assertEqual(caught.exception.code,check['expected']['diagnostic'])
            return root

    def test_public_omission_stays_a_bound_after_import(self):self.case(0)
    def test_explicit_transitive_spawn_remains_admitted(self):self.case(1)
    def test_genuinely_private_relay_still_infers(self):self.case(2)
    def test_explicit_empty_stays_a_bound_after_import(self):self.case(3)
    def test_entry_requires_its_own_spawn_authority(self):self.case(4)

    def test_export_identity_does_not_invent_explicit_empty_effect_syntax(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            (root/'lib.vive').write_text('module lib; pub domain N=0..7; pub leaf(x:N)->N {return x;}')
            (root/'entry.vive').write_text('module entry; import lib; pub run(x:lib.N)->lib.N {return lib.leaf(x);}')
            model = load(root/'entry.vive')
            provider_leaf = load(root/'lib.vive').api()['functions']['leaf']
            self.assertNotIn('effects', provider_leaf)
            self.assertEqual(model.functions['run']['calls'], ['lib.leaf'])
            self.assertFalse(model.functions['lib.leaf']['public'])
            self.assertEqual(model.functions['lib.leaf']['effects'], [])
            self.assertNotIn('effects',model.api('run')['functions']['run'])
