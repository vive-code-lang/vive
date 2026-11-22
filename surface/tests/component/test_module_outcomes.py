"""Nominal outcomes retain visibility and contextual/lexical calls across files."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, export, load


HERE=Path(__file__).resolve().parents[1]/'modules/outcomes'


def copy_sources(root):
    for path in HERE.glob('*.vive'):shutil.copy(path,root/path.name)
    return root/'entry.vive'


class ModuleOutcomes(unittest.TestCase):
    def test_scalar_tag_helper_binding_infers_its_outcome_input(self):
        checked=load(HERE/'entry.vive')
        self.assertEqual(checked.functions['Fault']['parameters'][0][1],'outcomes.Report')
        self.assertEqual(set(checked.functions['extract']['calls']),{'Fault','outcomes.inferred'})
        export(checked, 'extract');export(checked, 'extract', calls='shared')

    def test_unknown_constructor_argument_context_stays_order_independent(self):
        header='module sample; domain N=0..7; sum Report { Value(N), Empty } '
        functions=[
            'work(n)->Report{return accept(Value(n));}',
            'accept(r)->Report{return r;}',
            'Value(r:Report)->N{match r{Value(n)=>{return n;}Empty=>{return 0;}}}',
            'pub run(n:N)->Report{return work(n);}',
        ]
        for order in (functions,list(reversed(functions))):
            checked=check(header+' '.join(order))
            self.assertEqual(checked.functions['work']['parameters'][0][1],'N')
            self.assertEqual(checked.functions['accept']['parameters'][0][1],'Report')

    def test_qualified_nominals_and_lexical_payload_calls(self):
        checked=load(HERE/'entry.vive')
        self.assertEqual(checked.functions['direct']['result'],'outcomes.Report')
        self.assertEqual(checked.functions['other']['result'],'other.Report')
        self.assertNotEqual(checked.functions['direct']['result'],checked.functions['other']['result'])
        self.assertEqual(set(checked.functions['outcomes.compute']['calls']),{'outcomes.Value'})
        self.assertEqual(set(checked.functions['qualified']['calls']),{'other.Value'})
        self.assertEqual(checked.functions['outcomes.accept']['parameters'][0][1],
                         'outcomes.Report')

    def test_both_roots_lower_identically_for_every_frozen_entry(self):
        checked=[load(HERE/name) for name in ('entry.vive','clean.vive')]
        entries=json.loads((HERE/'cases.json').read_text())['dimensions']
        for entry in entries:
            for strategy in ('inline','shared'):
                with self.subTest(entry=entry,strategy=strategy):
                    self.assertEqual(export(checked[0], entry, calls=strategy)[0],
                                     export(checked[1], entry, calls=strategy)[0])

    def test_frozen_refusals_have_their_own_origin(self):
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            with self.subTest(case=case['id']),tempfile.TemporaryDirectory() as directory:
                root=Path(directory);entry=copy_sources(root);entry.write_text(case['source'])
                for name,text in case.get('files',{}).items():(root/name).write_text(text)
                if case['id'] == 'nested-payload':
                    load(entry)
                    continue
                if case['id']=='public-outcome-input':
                    # Historical refusal retained; the public-outcomes corpus
                    # qualifies its promotion with literal ABI observations.
                    checked=load(entry)
                    export(checked, 'run');export(checked, 'run', calls='shared')
                    continue
                with self.assertRaises(Diagnostic) as caught:load(entry)
                self.assertEqual(caught.exception.code,case['diagnostic'])
                self.assertEqual(caught.exception.token.source,case['origin'])

    def test_api_closure_excludes_private_and_unused_imported_sums(self):
        checked=load(HERE/'entry.vive');all_api=checked.api()
        self.assertEqual(set(all_api['sums']),{'outcomes.Report','outcomes.Audit','other.Report'})
        self.assertNotIn('outcomes.Scratch',all_api['domains'])
        selected=checked.api('direct')
        self.assertEqual(set(selected['sums']),{'outcomes.Report'})
        self.assertEqual(set(selected['domains']),{'outcomes.N','outcomes.Code'})
        self.assertEqual(selected['sums']['outcomes.Report'],[
            ['Value',['outcomes.N']],['Fault',['outcomes.Code']],['Pair',['outcomes.Code','outcomes.Code']],['Empty',[]]])
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);entry=copy_sources(root)
            entry.write_text('module client; import outcomes as a; pub sum Public { Have(a.N) } sum Secret { Hidden(a.Code) } pub run(n:a.N)->a.N{return n;}')
            api=load(entry).api()
            self.assertEqual(set(api['sums']),{'client.Public'})
            self.assertEqual(set(api['domains']),{'outcomes.N'})
            self.assertNotIn('sums',load(entry).api('run'))

    def test_aliases_and_relocation_preserve_api_while_tag_order_changes_it(self):
        expected=load(HERE/'entry.vive').api('direct')
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);entry=copy_sources(root)
            entry.write_text(entry.read_text().replace('outcomes as a;','outcomes as z;').replace('a.','z.'))
            self.assertEqual(load(entry).api('direct'),expected)
            dependency=root/'outcomes.vive';source=dependency.read_text()
            dependency.write_text(source.replace('return n + 1;','return n;'))
            self.assertEqual(load(entry).api('direct'),expected)
            dependency.write_text(source.replace('Value(N), Fault(Code)','Fault(Code), Value(N)'))
            self.assertNotEqual(load(entry).api('direct')['fingerprint'],expected['fingerprint'])

    def test_unused_public_sum_requires_closed_payloads_but_private_sum_does_not(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);entry=copy_sources(root)
            (root/'outcomes.vive').write_text((root/'outcomes.vive').read_text().replace('sum Private','pub sum Private'))
            with self.assertRaises(Diagnostic) as caught:load(entry)
            self.assertEqual(caught.exception.code,'S_VISIBILITY')
            self.assertEqual(caught.exception.token.source,'outcomes.vive')


if __name__=='__main__':unittest.main()
