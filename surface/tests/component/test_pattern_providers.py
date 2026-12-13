"""Synthetic provider-replay receipts; these tests do not qualify a compiler."""
from copy import deepcopy
from functools import cache
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.cross_layer import pattern_providers as p


@cache
def blobs(pin, path):
    if pin not in (p.SOURCE_FREEZE, p.SETUP_FREEZE):
        raise ValueError('unexpected fixture pin')
    return subprocess.check_output(['git', 'show', f'{pin}:{path}'], cwd=p.ROOT).decode()


def provider_source(path):
    return blobs(p.SOURCE_FREEZE, path)


def receipt():
    """Invent a complete transcript solely to exercise the receipt checker."""
    items = p.contracts(blobs)
    closures = {item['id']:p.closure(item['provider'],provider_source) for item in items}
    out = p.ROOT/'.local/object-model-research/pattern-bindings/synthetic-only'
    pin, python, lake = 'a'*40, '/synthetic/python', '/synthetic/lake'
    providers = {path:dict(mode=0o644,hex=provider_source(path).encode().hex()) for path in p.PROVIDERS}
    sources = {str(out/('source-'+item['id']+'.vive')):dict(mode=0o644,hex=item['source'].encode().hex()) for item in items}
    commands = []
    for label,argv in p.expected_actors(items,out,python,lake):
        code,stdout,stderr = 0,'',''
        if label == 'lake-version':
            stdout = 'Lake version SYNTHETIC\n'
        else:
            item = next(item for item in items if label.startswith(item['id']+'-'))
            if label.endswith('-source'):
                if item['role'] == 'admission-only':
                    stdout = json.dumps(dict(status='checked',profile='scalar-0',functions=5,core_admission='not-run'))
                else:
                    code = 2
                    diagnostic = dict(code=item['expected']['code'],message='synthetic diagnostic',line=1,column=1)
                    if 'location' in item:
                        diagnostic.update(item['location'],source='source-'+item['id']+'.vive')
                    stderr = json.dumps(dict(status='rejected',diagnostic=diagnostic))
            else:
                stdout = json.dumps(dict(version=1,entry=str(p.ROOT/item['provider']),
                    sources=[[str(p.ROOT/path),text] for path,text in closures[item['id']].items()],
                    interface=dict(procedures=[dict(name='synthetic_checked_procedure',params=[],
                        keyParams=[],orderParams=[],formals=[])],nominals=[])))
        commands.append(dict(label=label,argv=argv,cwd=str(p.CORE),outcome='completed',
                             returncode=code,stdout=stdout,stderr=stderr))
    labels = ['initial'] + [suffix for row in commands for suffix in (row['label']+'-before',row['label']+'-after')] + ['final']
    guards = [dict(label=label,revision=pin,dirty='',providers=deepcopy(providers),sources=deepcopy(sources)) for label in labels]
    texts = {path:text for group in closures.values() for path,text in group.items()}
    prefix = [(['rev-parse','HEAD'],pin+'\n'),(['diff',pin,pin,'--','core'],'')]
    prefix += [(['show',frozen+':'+p.PACKET+name],blobs(frozen,p.PACKET+name)) for frozen,name in (
        (p.SOURCE_FREEZE,'cases.json'),(p.SOURCE_FREEZE,'rejections.json'),(p.SETUP_FREEZE,'setup-corrections.json'))]
    prefix += [(['show',p.SOURCE_FREEZE+':'+path],texts[path]) for path in p.PROVIDERS]
    prefix += [(['show',pin+':'+path],text) for path,text in texts.items()]
    prefix += [pair for _ in guards for pair in ((['rev-parse','HEAD'],pin+'\n'),(['status','--porcelain','--',*p.DEPENDENCIES],''))]
    git = [dict(label='git',argv=['git',*args],cwd=str(p.ROOT),outcome='completed',returncode=0,
                stdout=stdout,stderr='') for args,stdout in prefix]
    report = dict(status='passed-pattern-provider-checks',source_revision=pin,core_tools_built_from=pin,
        freeze_revision=p.SOURCE_FREEZE,setup_revision=p.SETUP_FREEZE,artifacts=str(out),python=python,lake=lake,
        contracts=items,closures=closures,provider_files=providers,commands=commands,git=git,guards=guards,
        coverage=dict(source_checks=4,refusals=3,admissions=1,checked_snapshots=8,actors=13,guards=28,Reference=0,native=0))
    return report,items,closures


class PatternProviderReceipts(unittest.TestCase):
    def setUp(self):
        self.report,self.items,self.closures = receipt()

    def validate(self):
        p.validate_report(self.report,self.items,self.closures)

    def test_synthetic_complete_receipt_and_independent_location(self):
        self.validate()
        self.assertEqual(self.items[2]['location'],{'line':31,'column':32})
        self.assertEqual(len(self.report['commands']),13)

    def test_missing_duplicate_and_reordered_actors_fail(self):
        original = deepcopy(self.report)
        for mode in ('missing','duplicate','reordered'):
            self.report = deepcopy(original)
            rows = self.report['commands']
            if mode == 'missing': rows.pop(2)
            elif mode == 'duplicate': rows[2] = deepcopy(rows[1])
            else: rows[1],rows[2] = rows[2],rows[1]
            with self.subTest(mode=mode),self.assertRaises(ValueError): self.validate()

    def test_wrong_source_command_or_working_directory_fails(self):
        for key,value in (('cwd','/elsewhere'),('argv',['python','wrong.py'])):
            original = deepcopy(self.report['commands'][2]); self.report['commands'][2][key] = value
            with self.subTest(key=key),self.assertRaises(ValueError): self.validate()
            self.report['commands'][2] = original

    def test_using_refusal_must_point_to_candidate(self):
        row = next(row for row in self.report['commands'] if row['label'] == p.IDS[2]+'-source')
        answer = json.loads(row['stderr']); answer['diagnostic']['line'] = 15
        row['stderr'] = json.dumps(answer)
        with self.assertRaisesRegex(ValueError,'missed the candidate'): self.validate()

    def test_bool_status_integer_and_wrong_refusal_stream_fail(self):
        row = self.report['commands'][2]; row['returncode'] = False
        with self.assertRaises(ValueError): self.validate()
        row['returncode'] = 2; row['stdout'] = '{}'
        with self.assertRaises(ValueError): self.validate()
        row['stdout'] = ''; row['stderr'] = row['stderr'].replace('S_RESOURCE','S_LIBRARY')
        with self.assertRaises(ValueError): self.validate()

    def test_missing_closure_or_changed_interface_fails(self):
        original = self.report['commands'][3]['stdout']
        value = json.loads(original); value['sources'].pop()
        self.report['commands'][3]['stdout'] = json.dumps(value)
        with self.assertRaises(ValueError): self.validate()
        value = json.loads(original); value['interface']['procedures'][0]['name'] = 'changed'
        self.report['commands'][3]['stdout'] = json.dumps(value)
        with self.assertRaises(ValueError): self.validate()

    def test_provider_and_materialized_source_modes_and_bytes_fail(self):
        original = deepcopy(self.report)
        for field,key in (('providers',p.PROVIDERS[0]),('sources',next(iter(original['guards'][0]['sources'])))):
            self.report = deepcopy(original)
            self.report['guards'][4][field][key]['mode'] = 0o600
            with self.subTest(field=field),self.assertRaises(ValueError): self.validate()
        self.report = deepcopy(original)
        self.report['provider_files'][p.PROVIDERS[0]]['hex'] = '00'
        with self.assertRaises(ValueError): self.validate()

    def test_missing_guards_or_mismatched_git_receipts_fail(self):
        self.report['guards'].pop()
        with self.assertRaises(ValueError): self.validate()
        self.report,self.items,self.closures = receipt()
        self.report['git'][-1]['stdout'] = ' M core/file\n'
        with self.assertRaises(ValueError): self.validate()

    def test_strict_json_and_snapshot_version(self):
        for text in ('{"status":0,"status":1}', '{"value":NaN}'):
            with self.assertRaises(ValueError): p.decode(text)
        row = self.report['commands'][1]; value = json.loads(row['stdout']); value['version'] = True
        row['stdout'] = json.dumps(value)
        with self.assertRaises(ValueError): self.validate()

    def test_incomplete_report_cannot_pass(self):
        self.report['status'] = 'running'
        with self.assertRaises(ValueError): self.validate()

    def test_literal_import_reader_rejects_unguarded_and_unknown_forms(self):
        for source in ('import ../../outside.vive\n', 'import "quoted.vive"\n'):
            with self.subTest(source=source),self.assertRaises(ValueError):
                p.closure(p.PROVIDERS[0],lambda path:source)

    def test_fake_startup_failure_retains_streams_and_refuses_overwrite(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve(); out = root/'.local/object-model-research/pattern-bindings/run'
            failure = subprocess.TimeoutExpired(['git'],180,output='partial stdout',stderr='partial stderr')
            args = ['--artifacts',str(out),'--lake','/fake/lake','--core-built-from','a'*40]
            with patch.object(p,'ROOT',root),patch.object(p,'run_process',side_effect=failure) as actor:
                self.assertEqual(p.main(args),1)
                self.assertEqual(actor.call_count,1)
                report = json.loads((out/'report.json').read_text())
                self.assertEqual(report['status'],'failed')
                self.assertEqual(report['git'][0]['stdout'],'partial stdout')
                self.assertEqual(report['git'][0]['stderr'],'partial stderr')
                with self.assertRaises(FileExistsError): p.main(args)
                self.assertEqual(actor.call_count,1)


if __name__ == '__main__':
    unittest.main()
