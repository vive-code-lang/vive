"""Explicit provider admission preserves the public Source-only group default."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider
from surface.tools import export_groups, provider_snapshot

ROOT=Path(__file__).resolve().parents[3]
FIXTURE=ROOT/'surface/tests/build/library-provider'


def library():
    def formal(name,entry,ok,err):
        return dict(name=name,ty={'kind':'word'},entry=entry,ok=ok,err=err,loanFrom=None)
    return Provider.for_source(FIXTURE/'provider/root.vive',dict(nominals=[],procedures=[
        dict(name='mix',params=[],orderParams=[],keyParams=[],
             formals=[formal('n',True,True,True),formal('out',False,True,False)])]))


class ProviderExportGroups(unittest.TestCase):
    def test_provider_import_paths_round_trip_through_emitted_core(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            provider = base / 'provider (1) #test.vive'
            worker = base / 'say "hello".vive'
            worker.write_text('fn mix(n:word) -> out:word = n\n')
            provider.write_text('pub imports ' + json.dumps(worker.stem) + '\n')
            checked = provider_snapshot.capture(provider, engine='surface')
            plan = export_groups.prepare(FIXTURE/'source.vive', ['run'], library=checked,
                                         allow_provider=True, output_dir=base)
            emitted = base / 'run.vive'
            emitted.write_text(plan['files']['0-run.vive'])
            linked = provider_snapshot.capture(emitted, engine='surface')
            self.assertEqual(linked.sources[1:], checked.sources)

    def test_existing_group_default_rejects_explicit_provider(self):
        with self.assertRaises(Diagnostic) as caught:
            export_groups.prepare(FIXTURE/'source.vive',['run'],library=library())
        self.assertEqual(caught.exception.code,'S_EXPORT_GROUP')

    def test_explicit_gate_retains_exact_plan_and_source_contract(self):
        plan=export_groups.prepare(FIXTURE/'source.vive',['run'],library=library(),allow_provider=True)
        binding,=plan['bindings'].values()
        self.assertEqual(binding['callee'], 'mix')
        self.assertEqual([f['type'] for f in binding['formals']], ['word', 'word'])
        self.assertEqual(binding['inputs'], [0])
        self.assertEqual(binding['ok'], {'outputs': [1], 'singleton': None})
        self.assertEqual(binding['err'], {'outputs': [], 'singleton': 0})
        self.assertEqual(plan['manifest']['entries'][0]['api']['domains']['N'],[0,100])
        export_groups.fresh(plan)

    def test_truthy_flags_and_missing_library_do_not_grant_authority(self):
        for value in [True,1,'yes']:
            with self.subTest(value=value),self.assertRaises(export_groups.ExportGroupError):
                export_groups.prepare(FIXTURE/'source.vive',['run'],allow_provider=value)

    def test_staged_source_contracts_keep_their_declared_module(self):
        original=export_groups.prepare(FIXTURE/'source.vive',['run'],library=library(),allow_provider=True)
        with tempfile.TemporaryDirectory() as directory:
            source=Path(directory)/'source.vive'
            source.write_text((FIXTURE/'source.vive').read_text())
            moved=export_groups.prepare(source,['run'],library=library(),allow_provider=True)
        self.assertEqual(original['bindings'],moved['bindings'])
        self.assertEqual(original['manifest']['entries'][0]['api'],moved['manifest']['entries'][0]['api'])


if __name__=='__main__':
    unittest.main()
