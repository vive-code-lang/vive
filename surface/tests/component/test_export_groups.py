"""Pure candidate groups preserve normal exports and reject stale publication."""
from contextlib import redirect_stdout,redirect_stderr
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Diagnostic,Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools import export_groups as groups

HERE=Path(__file__).parents[1]/'export-groups'
ENTRIES=['square','small','doubled','classify']


class ExportGroups(unittest.TestCase):
    def source(self,directory):
        path=directory/'program.vive';shutil.copyfile(HERE/'program.vive',path);return path

    def test_every_entry_uses_normal_core_api_and_map_with_portable_paths(self):
        for calls in ('inline','shared'):
            plan=groups.prepare(HERE/'program.vive',ENTRIES,calls=calls)
            checked=load(HERE/'program.vive')
            self.assertEqual(plan['manifest']['core_admission'],'not-run')
            for item in plan['manifest']['entries']:
                text,mapping=(Emitter(checked).program_export(item['entry']) if calls=='inline'
                    else emit_shared(checked,item['entry']))
                self.assertEqual(plan['files'][item['core']],text)
                self.assertEqual(json.loads(plan['files'][item['source_map']]),dict(source='program.vive',mappings=mapping))
                self.assertEqual(item['api'],checked.api(item['entry']))
            with tempfile.TemporaryDirectory() as path:
                source=Path(path)/'case.vive'
                source.write_text('module case;domain N=0..1;pub A(x:N)->N{return x;}pub a(x:N)->N{return x;}')
                product=groups.prepare(source,['A','a'])
                names=list(product['files']);self.assertEqual(len(names),len({n.casefold() for n in names}))

    def test_internal_bundle_uses_existing_named_exports_and_ordered_imports(self):
        for calls in ('inline','shared'):
            plan=groups.prepare(HERE/'program.vive',ENTRIES,calls=calls,bundle=True)
            default=groups.prepare(HERE/'program.vive',ENTRIES,calls=calls)
            checked=load(HERE/'program.vive')
            self.assertEqual(plan['files']['exports.vive'],
                'import storage\nimport 0-square.vive\nimport 1-small.vive\nimport 2-doubled.vive\nimport 3-classify.vive\n')
            self.assertEqual(plan['manifest']['core_module'],'exports.vive')
            self.assertEqual(plan['manifest']['revision'],default['manifest']['revision'])
            self.assertNotIn('core_module',default['manifest']);self.assertNotIn('exports.vive',default['files'])
            for index,item in enumerate(plan['manifest']['entries']):
                root='bundle_entry_'+str(index)
                text,mapping=(Emitter(checked).program_export(item['entry'],export_name=root) if calls=='inline'
                    else emit_shared(checked,item['entry'],export_name=root))
                self.assertEqual(item['core_entry'],root)
                self.assertEqual(plan['files'][item['core']],text)
                self.assertEqual(json.loads(plan['files'][item['source_map']])['mappings'],mapping)
                self.assertEqual(item['api'],default['manifest']['entries'][index]['api'])
        private=groups.prepare(HERE/'bundle-privacy.vive',['twice'],calls='shared',bundle=True)
        self.assertIn('private proc surface_fn_1 ',private['files']['0-twice.vive'])

    def test_internal_bundle_completion_includes_module_and_refuses_late_failures(self):
        for fault in ('none','source','io'):
            with self.subTest(fault=fault),tempfile.TemporaryDirectory() as path:
                directory=Path(path);source=self.source(directory);destination=directory/'bundle'
                plan=groups.prepare(source,ENTRIES,bundle=True);original=Path.open
                def open_file(file,*args,**kwargs):
                    if file==destination/'exports.vive':
                        if fault=='io':raise OSError('independent aggregation write failure')
                        if fault=='source':
                            with original(source,'a') as stream:stream.write('\n// source changed before completion\n')
                    return original(file,*args,**kwargs)
                with patch.object(Path,'open',open_file):
                    if fault=='none':receipt=groups.publish(plan,destination)
                    else:
                        with self.assertRaises((OSError,groups.ExportGroupError)):groups.publish(plan,destination)
                if fault=='none':
                    self.assertEqual(receipt['core_module'],'exports.vive')
                    self.assertEqual(json.loads((destination/'manifest.json').read_text()),plan['manifest'])
                    self.assertEqual((destination/'exports.vive').read_text(),plan['files']['exports.vive'])
                else:self.assertFalse(destination.exists())

    def test_bundle_requires_boolean_selection_and_normal_launcher_returns_module(self):
        for value in ('true',1,None):
            with self.subTest(value=value),self.assertRaises(groups.ExportGroupError):
                groups.prepare(HERE/'program.vive',['square'],bundle=value)
        with tempfile.TemporaryDirectory() as path:
            destination=Path(path)/'bundle'
            result=subprocess.run([str(HERE.parents[2]/'surface/vive'),'emit-core-exports',str(HERE/'program.vive'),
                '--entry','square','--bundle','--output-dir',str(destination)],capture_output=True,text=True,timeout=10)
            self.assertEqual((result.returncode,result.stderr),(0,''))
            self.assertEqual(json.loads(result.stdout)['core_module'],'exports.vive')
            self.assertEqual(json.loads((destination/'manifest.json').read_text())['entries'][0]['core_entry'],'bundle_entry_0')

    def test_bundle_crash_during_module_write_cannot_complete_or_replace(self):
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path);source=self.source(directory);destination=directory/'interrupted'
            script='''import os,sys
from pathlib import Path
from surface.tools import export_groups as g
original=Path.open
def abrupt(file,*args,**kwargs):
    if file==Path(sys.argv[2])/'exports.vive':os._exit(47)
    return original(file,*args,**kwargs)
plan=g.prepare(sys.argv[1],['square','classify'],bundle=True)
Path.open=abrupt
g.publish(plan,sys.argv[2])
'''
            result=subprocess.run([sys.executable,'-c',script,str(source),str(destination)],
                cwd=HERE.parents[2],capture_output=True,text=True,timeout=10)
            self.assertEqual((result.returncode,result.stdout,result.stderr),(47,'',''))
            self.assertTrue(destination.is_dir());self.assertFalse((destination/'manifest.json').exists())
            with self.assertRaises(FileExistsError):groups.publish(groups.prepare(source,['square'],bundle=True),destination)

    def test_invalid_last_private_duplicate_and_over_budget_entries_publish_nothing(self):
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path);source=self.source(directory)
            for entries in ([],['square','square'],['square','hidden'],['square','missing'],
                    ['../square'],['square;'],[f'entry{i}' for i in range(9)]):
                with self.subTest(entries=entries),self.assertRaises((Diagnostic,groups.ExportGroupError)):
                    groups.prepare(source,entries)
                self.assertEqual(set(directory.iterdir()),{source})

    def test_modules_are_fresh_between_requests_and_old_plans_refuse(self):
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path);shutil.copytree(HERE/'modules',directory/'modules')
            source=directory/'modules/entry.vive';dependency=source.parent/'values.vive'
            before=groups.prepare(source,['square','next'])
            self.assertEqual(before['manifest']['revision_scope'],'complete-module-source-graph')
            dependency.write_text(dependency.read_text().replace('return R(x)*R(x);','return R(x)+R(x);'))
            with self.assertRaises(groups.ExportGroupError):groups.publish(before,directory/'old')
            self.assertFalse((directory/'old').exists())
            after=groups.prepare(source,['square','next'])
            self.assertNotEqual(before['manifest']['revision'],after['manifest']['revision'])
            self.assertNotEqual(before['files']['0-square.vive'],after['files']['0-square.vive'])

    def test_root_and_dependency_symlink_retargets_refuse_old_plans(self):
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path);first=self.source(directory);second=directory/'second.vive'
            second.write_text(first.read_text().replace('return R(x)*R(x);','return R(x)+R(x);'))
            link=directory/'source.vive';link.symlink_to(first)
            plan=groups.prepare(link,['square']);link.unlink();link.symlink_to(second)
            with self.assertRaises(groups.ExportGroupError):groups.publish(plan,directory/'root-retarget')
            self.assertFalse((directory/'root-retarget').exists())
            shutil.copytree(HERE/'modules',directory/'modules');root=directory/'modules/entry.vive'
            original=root.parent/'values.vive';a=root.parent/'first.vive';original.rename(a)
            b=root.parent/'second.vive';b.write_text(a.read_text().replace('return R(x)*R(x);','return R(x)+R(x);'))
            original.symlink_to(a);plan=groups.prepare(root,['square'])
            original.unlink();original.symlink_to(b)
            with self.assertRaises(groups.ExportGroupError):groups.publish(plan,directory/'dependency-retarget')
            self.assertFalse((directory/'dependency-retarget').exists())

    def test_late_source_change_or_io_error_cannot_complete_a_group(self):
        for fault in ('source','io'):
            with self.subTest(fault=fault),tempfile.TemporaryDirectory() as path:
                directory=Path(path);source=self.source(directory);destination=directory/'out'
                plan=groups.prepare(source,ENTRIES);original=Path.open;changed=False
                def open_file(file,*args,**kwargs):
                    nonlocal changed
                    if file.parent==destination and file.name.endswith('.map.json') and not changed:
                        changed=True
                        if fault=='io':raise OSError('independent late write failure')
                        with original(source,'a') as stream:stream.write('\n// concurrent source edit\n')
                    return original(file,*args,**kwargs)
                with patch.object(Path,'open',open_file),self.assertRaises((OSError,groups.ExportGroupError)):
                    groups.publish(plan,destination)
                self.assertFalse(destination.exists())

    def test_existing_destinations_survive_and_manifest_is_complete(self):
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path);source=self.source(directory);plan=groups.prepare(source,ENTRIES)
            occupied=directory/'occupied';occupied.mkdir();marker=occupied/'original';marker.write_text('keep')
            empty=directory/'empty';empty.mkdir();file=directory/'file';file.write_text('keep')
            link=directory/'link';link.symlink_to(occupied,target_is_directory=True)
            for destination in (occupied,empty,file,link):
                with self.subTest(destination=destination.name),self.assertRaises(FileExistsError):groups.publish(plan,destination)
            self.assertEqual(marker.read_text(),'keep');self.assertEqual(file.read_text(),'keep');self.assertTrue(link.is_symlink())
            destination=directory/'exports';receipt=groups.publish(plan,destination)
            self.assertEqual(receipt['entries'],ENTRIES)
            self.assertEqual(json.loads((destination/'manifest.json').read_text()),plan['manifest'])
            self.assertFalse((destination/'.manifest.pending').exists())
            self.assertEqual({p.name for p in destination.iterdir()},set(plan['files'])|{'manifest.json'})

    def test_normal_profile_stays_closed_to_providers_bytes_and_bad_source(self):
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path);source=directory/'input.vive'
            for text in ('module m;domain N=0..1;raw(x:N)->N;pub main(x:N)->N{return raw(x);}',
                    (HERE.parent/'libraries/borrowed-bytes/av1/program.vive').read_text(),
                    'module m;pub main( -> broken;'):
                source.write_text(text)
                with self.assertRaises((Diagnostic,groups.ExportGroupError)):groups.prepare(source,['main'])
            source.write_text('module m;domain Bytes=0..1;pub main(x:Bytes)->Bytes{return x;}')
            self.assertEqual(groups.prepare(source,['main'])['manifest']['profile'],'scalar-0')

    def test_abrupt_process_exit_never_leaves_a_completed_manifest(self):
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path);source=self.source(directory);destination=directory/'interrupted'
            script='''import os,sys
from pathlib import Path
from surface.tools import export_groups as g
original=Path.open
def abrupt(file,*args,**kwargs):
    if file.parent==Path(sys.argv[2]) and file.name.endswith('.map.json'):os._exit(47)
    return original(file,*args,**kwargs)
plan=g.prepare(sys.argv[1],['square','classify'])
Path.open=abrupt
g.publish(plan,sys.argv[2])
'''
            result=subprocess.run([sys.executable,'-c',script,str(source),str(destination)],
                cwd=HERE.parents[2],capture_output=True,text=True,timeout=10)
            self.assertEqual((result.returncode,result.stdout,result.stderr),(47,'',''))
            self.assertTrue(destination.is_dir());self.assertFalse((destination/'manifest.json').exists())
            with self.assertRaises(FileExistsError):groups.publish(groups.prepare(source,['square']),destination)

    def test_cli_has_concise_success_and_failure(self):
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path);source=self.source(directory);destination=directory/'out'
            stdout,stderr=io.StringIO(),io.StringIO()
            with redirect_stdout(stdout),redirect_stderr(stderr):
                code=groups.main([str(source),'--entry','square','--entry','classify','--output-dir',str(destination)])
            self.assertEqual(code,0);self.assertFalse(stderr.getvalue())
            self.assertEqual(json.loads(stdout.getvalue())['core_admission'],'not-run')
            stdout,stderr=io.StringIO(),io.StringIO()
            with redirect_stdout(stdout),redirect_stderr(stderr):
                code=groups.main([str(source),'--entry','square','--output-dir',str(destination)])
            self.assertEqual(code,2);self.assertFalse(stdout.getvalue())
            self.assertEqual(json.loads(stderr.getvalue())['diagnostic']['code'],'S_OUTPUT_EXISTS')

    def test_normal_dispatch_uses_the_same_checked_export_group(self):
        from surface.compiler.cli import main
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path);source=self.source(directory);destination=directory/'normal'
            stdout,stderr=io.StringIO(),io.StringIO()
            with redirect_stdout(stdout),redirect_stderr(stderr):
                code=main(['emit-core-exports',str(source),'--entry','square','--entry','classify','--output-dir',str(destination)])
            self.assertEqual(code,0);self.assertFalse(stderr.getvalue())
            self.assertEqual(json.loads(stdout.getvalue())['entries'],['square','classify'])
            self.assertEqual(json.loads((destination/'manifest.json').read_text())['core_admission'],'not-run')

    def test_actual_launcher_works_outside_the_repository_with_spaced_paths(self):
        with tempfile.TemporaryDirectory(prefix='vive export group ') as path:
            directory=Path(path);source=self.source(directory);destination=directory/'normal exports'
            result=subprocess.run([str(HERE.parents[2]/'surface/vive'),'emit-core-exports',str(source),
                '--entry','square','--entry','classify','--output-dir',str(destination)],cwd=directory,
                capture_output=True,text=True,timeout=10)
            self.assertEqual((result.returncode,result.stderr),(0,''))
            self.assertEqual(json.loads(result.stdout)['entries'],['square','classify'])
            self.assertTrue((destination/'manifest.json').is_file())


if __name__=='__main__':unittest.main()
