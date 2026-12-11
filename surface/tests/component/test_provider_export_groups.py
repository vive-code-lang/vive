"""Checked provider selection and publication of callable exports."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, bind_inputs, check, export, load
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
    def test_cli_bundle_calls_one_provider_from_two_entries(self):
        src = FIXTURE.parent / 'library-provider-group/source.vive'
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'group'
            subprocess.check_output([ROOT/'vive', 'emit-core-exports', src, '--bundle',
                '--core-library', FIXTURE/'provider/root.vive', '--entry', 'run', '--entry', 'raw',
                '--output-dir', output])
            manifest = json.loads((output/'manifest.json').read_text())
            for row, expected in zip(manifest['entries'], (44, [0, 44]), strict=True):
                args = [ROOT/'vive', 'run', output/manifest['core_module'], row['core_entry'], '1']
                self.assertEqual(json.loads(subprocess.check_output(args)), dict(status='ok', result=expected))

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
            worker.write_text('fn mix(n:word) -> out:word = n + 1\n')
            with self.assertRaises(export_groups.ExportGroupError) as failure:
                export_groups.publish(plan, base/'changed')
            self.assertEqual(failure.exception.code, 'S_STALE')
            self.assertFalse((base/'changed').exists())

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

    def test_shared_helpers_skip_public_names_with_unavailable_signatures(self):
        provider = library()
        source = """module client;
domain N=0..100;
domain Error=0..0;
mix(n:N)->Result[N,Error];
identity(n:N)->N{return n;}
pub run(n:N)->N {
  match mix(n) {
    Ok(v)=>{return identity(v);}
    Err(_)=>{return 0;}
  }
}"""

        def emitted_names():
            core, _ = export(check(source, provider), 'run', calls='shared')
            return [line.split()[1] for line in core.splitlines() if line.startswith('proc ')]

        _, helper = emitted_names()
        provider.interface['procedures'].append(dict(name=helper))
        self.assertNotIn(helper, emitted_names())

    def test_imported_procedures_cannot_replace_generated_entries(self):
        provider = library()
        procedures = provider.interface['procedures']
        procedures.extend(dict(procedures[0], name=n) for n in ('main', 'surface_export'))
        program = load(FIXTURE / 'source.vive', provider)
        with self.assertRaisesRegex(RuntimeError, 'surface_export.*--export-name'):
            export(program, 'run')
        core, _ = export(program, 'run', export_name='run_client')
        self.assertIn('proc run_client ', core)
        with self.assertRaisesRegex(RuntimeError, 'main.*private'):
            bind_inputs(program, 'run', [5])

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
