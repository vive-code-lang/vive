"""Local synthetic archives only. No subprocess/download/real catalog access."""
import argparse
import ast
from contextlib import contextmanager
from copy import deepcopy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import stat
import tarfile
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
SUBJECT = HERE.parents[1]/"scripts/artifacts.py"
LEGACY = HERE/"fixtures/legacy_artifacts.py"
OUTPUT = None


def digest(raw): return hashlib.sha256(raw).hexdigest()


class LocalRestore(unittest.TestCase):
    def setUp(self):
        if OUTPUT is None:
            self.case = Path(tempfile.mkdtemp(prefix='vive-artifact-local-')).resolve()
        else:
            self.case = OUTPUT/self._testMethodName; self.case.mkdir()
        self.root = self.case/'checkout'; self.root.mkdir()
        spec = importlib.util.spec_from_file_location('_inventory_subject_'+self._testMethodName,SUBJECT)
        self.subject = importlib.util.module_from_spec(spec); spec.loader.exec_module(self.subject)
        self.subject.ROOT = self.root; self.subject.CATALOG = self.root/'catalog.json'
        self.download_calls = []; self.temp_count = 0; self.local_count = 0
        self.real_temporary_directory = tempfile.TemporaryDirectory
        real_named = self.subject.tempfile.NamedTemporaryFile
        @contextmanager
        def owned_temporary(**unused):
            self.temp_count += 1
            directory = self.case/('staging-'+str(self.temp_count)); directory.mkdir()
            yield str(directory)  # Retain owned synthetic task staging.
        @contextmanager
        def owned_local(**options):
            # Preserve even newly created publication temporaries outside the
            # fake cache. No preexisting or synthetic file is deleted here.
            self.local_count += 1
            stream = real_named(**options,delete=False)
            try:
                yield stream
            finally:
                stream.close()
                os.rename(stream.name,self.case/('retained-local-'+str(self.local_count)))
        def local_archive(entry, paths, directory, source):
            self.download_calls.append(dict(entry=deepcopy(entry),paths=paths,source=source))
            return self.archive
        self.patches = [patch.object(self.subject,'download',side_effect=local_archive),
            patch.object(self.subject.tempfile,'TemporaryDirectory',side_effect=owned_temporary),
            patch.object(self.subject.tempfile,'NamedTemporaryFile',side_effect=owned_local),
            patch.object(self.subject.subprocess,'run',side_effect=AssertionError('subprocess forbidden in local synthetic controls'))]
        for item in self.patches: item.start()
        self.addCleanup(lambda: [item.stop() for item in reversed(self.patches)])

    def asset(self, label='sample', contents=None):
        contents = contents or {'run/report.json': (b'{"synthetic":true}\n',0o640),
                                'tools/read.py': ('print("α")\n'.encode(),0o755)}
        entry = dict(restore_format='evidence-cache-v1',tag='synthetic-only',asset=label+'.tar.gz',
            directory='.research-cache/evidence/pattern-in-scope/'+label,
            inventory='docs/artifacts/inventories/'+label+'.json',bytes=sum(len(raw) for raw,_ in contents.values()))
        inventory = dict(format='vive-evidence-cache-inventory/1',files=[
            dict(path=name,bytes=len(raw),mode=format(mode,'04o'),sha256=digest(raw)) for name,(raw,mode) in contents.items()])
        self.write_inventory(entry,inventory); self.make_tar(label,[(name,raw,mode,tarfile.REGTYPE) for name,(raw,mode) in contents.items()])
        return entry,inventory,contents

    def write_inventory(self, entry, inventory):
        path = self.root/entry['inventory']; path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(json.dumps(inventory)+'\n')

    def make_tar(self, label, records):
        self.archive = self.case/(label+'.tar.gz')
        with tarfile.open(self.archive,'w:gz') as output:
            for name,raw,mode,kind in records:
                info = tarfile.TarInfo(name); info.mode = mode; info.type = kind
                if kind in (tarfile.SYMTYPE,tarfile.LNKTYPE): info.linkname = 'run/report.json'
                if kind == tarfile.REGTYPE: info.size = len(raw)
                output.addfile(info,io.BytesIO(raw) if kind == tarfile.REGTYPE else None)

    def assert_contents(self, entry, contents):
        root = self.root/entry['directory']
        self.assertEqual({p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file()},set(contents))
        for name,(raw,mode) in contents.items():
            path = root/name; self.assertEqual(path.read_bytes(),raw); self.assertEqual(stat.S_IMODE(path.stat().st_mode),mode)

    def test_legacy_code_and_original_paths_are_preserved(self):
        before = {n.name:n for n in ast.parse((LEGACY).read_bytes()).body if isinstance(n,ast.FunctionDef)}
        after = {n.name:n for n in ast.parse((SUBJECT).read_bytes()).body if isinstance(n,ast.FunctionDef)}
        for name in ('members','download','ensure','main'):
            self.assertEqual(ast.dump(before[name]),ast.dump(after[name]),name)
        directory = self.root/'legacy/results'; directory.mkdir(parents=True)
        rules = '# synthetic-only/old.tar.gz\n/capture.bin\n/existing.bin\n# end\n'
        (directory/'.gitignore').write_text(rules); (directory/'existing.bin').write_bytes(b'leave old file unchanged')
        entry = dict(tag='synthetic-only',asset='old.tar.gz',directory='legacy/results',bytes=13,git_source='1'*40,
                     tracked_members=['tracked/fixture.txt'])
        self.make_tar('old',[('legacy/results/capture.bin',b'old\0bytes',0o600,tarfile.REGTYPE),
            ('legacy/results/existing.bin',b'archive version',0o644,tarfile.REGTYPE),('tracked/fixture.txt',b'tracked',0o644,tarfile.REGTYPE)])
        self.assertEqual(self.subject.restore(entry,'git'),1)
        self.assertEqual((directory/'capture.bin').read_bytes(),b'old\0bytes')
        self.assertEqual(stat.S_IMODE((directory/'capture.bin').stat().st_mode),0o600)
        self.assertEqual((directory/'existing.bin').read_bytes(),b'leave old file unchanged')
        self.assertEqual((directory/'.gitignore').read_text(),rules)
        self.assertEqual(self.download_calls[0]['source'],'git')
        self.assertEqual(self.download_calls[0]['paths'],['legacy/results/capture.bin','legacy/results/existing.bin','tracked/fixture.txt'])
        self.assertFalse((self.root/'.research-cache').exists()); self.assertFalse((self.root/'tracked/fixture.txt').exists())

    def test_linked_script_restores_directory_relative_members(self):
        script = self.root / 'scripts/artifacts.py'
        script.parent.mkdir()
        script.symlink_to(SUBJECT)
        spec = importlib.util.spec_from_file_location('linked_artifacts', script)
        linked = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(linked)

        catalog = self.root / 'docs/artifacts/catalog.json'
        catalog.parent.mkdir(parents=True)
        entry = dict(tag='release', asset='sample.tar.gz', directory='receipts', relative_members=True)
        catalog.write_text(json.dumps({'sample': [entry]}))
        directory = self.root / 'receipts'
        directory.mkdir()
        (directory / '.gitignore').write_text('# release/sample.tar.gz\n/stock/summary\n# end\n')
        self.make_tar('sample', [('stock/summary', b'row', 0o644, tarfile.REGTYPE)])
        with patch.object(linked, 'download', return_value=self.archive):
            linked.ensure('sample')
        self.assertEqual((directory / 'stock/summary').read_bytes(), b'row')

    def test_cache_exact_bytes_modes_and_complete_no_download(self):
        entry,_,contents = self.asset()
        physical_temp = self.case/'physical-temp'
        physical_temp.mkdir()
        selected_temp = self.case/'system-temp'
        selected_temp.symlink_to(physical_temp, target_is_directory=True)
        with patch.object(tempfile, 'tempdir', str(selected_temp)), \
             patch.object(tempfile, 'TemporaryDirectory', self.real_temporary_directory):
            self.assertEqual(self.subject.restore(entry,'auto'),2)
        self.assert_contents(entry,contents)
        self.assertEqual(self.download_calls[0]['source'],'release')
        self.assertEqual(self.subject.restore(entry,'release'),0); self.assertEqual(len(self.download_calls),1)
        self.assertFalse((self.root/entry['directory']/'.gitignore').exists())

    def test_matching_partial_cache_is_resumed_without_overwrite(self):
        entry,_,contents = self.asset(); name = sorted(contents)[0]; path = self.root/entry['directory']/name
        path.parent.mkdir(parents=True); path.write_bytes(contents[name][0]); path.chmod(contents[name][1]); old = path.stat()
        self.assertEqual(self.subject.restore(entry,'release'),1); self.assert_contents(entry,contents)
        self.assertEqual((path.stat().st_ino,path.stat().st_mtime_ns,path.stat().st_ctime_ns),(old.st_ino,old.st_mtime_ns,old.st_ctime_ns))

    def test_malformed_inventory_and_unknown_roots_fail_before_download(self):
        edits = [lambda e,v:v['files'].append(deepcopy(v['files'][0])),
            lambda e,v:v['files'][0].update(path='/absolute'),lambda e,v:v['files'][0].update(path='../parent'),
            lambda e,v:v['files'][0].update(path='a//b'),lambda e,v:v['files'][0].update(path='a\\b'),
            lambda e,v:v['files'][0].update(path='.local/credentials'),lambda e,v:v['files'][0].update(path='.research-cache/checkout/file'),
            lambda e,v:v['files'][0].update(bytes=True),lambda e,v:v['files'][0].update(bytes=1.0),
            lambda e,v:v['files'][0].update(mode='4644'),lambda e,v:v['files'][0].update(sha256='0'*63),
            lambda e,v:v['files'][0].update(unexpected=True),lambda e,v:e.update(directory='.research-cache/evidence/other/sample'),
            lambda e,v:e.update(directory='.research-cache/evidence/pattern-in-scope/sample/nested'),
            lambda e,v:e.update(inventory='untracked/manifest.json'),lambda e,v:e.update(git_source='1'*40),
            lambda e,v:e.update(tracked_members=[]),lambda e,v:e.update(restore_format='unknown'),
            lambda e,v:e.update(bytes=True),lambda e,v:e.update(asset='../asset.tar.gz')]
        for index,edit in enumerate(edits):
            with self.subTest(index=index):
                entry,value,_ = self.asset('bad-'+str(index)); original_inventory = self.root/entry['inventory']
                edit(entry,value); original_inventory.write_text(json.dumps(value))
                with self.assertRaises(ValueError): self.subject.restore(entry,'release')
        entry,value,_ = self.asset('overlap'); value['files'][0]['path'] = 'tools'; self.write_inventory(entry,value)
        with self.assertRaisesRegex(ValueError,'overlapping'): self.subject.restore(entry,'release')
        entry,_,_ = self.asset('duplicate-key'); (self.root/entry['inventory']).write_text('{"format":1,"format":2,"files":[]}')
        with self.assertRaisesRegex(ValueError,'duplicate'): self.subject.restore(entry,'release')
        self.assertEqual(self.download_calls,[]); self.assertFalse((self.root/'.research-cache').exists())

    def test_archive_type_membership_hash_and_modes_precede_publication(self):
        for name in ('duplicate','symlink','hardlink','directory','extra','missing','hash','mode','size'):
            with self.subTest(fault=name):
                entry,_,contents = self.asset(name); records = [(p,raw,mode,tarfile.REGTYPE) for p,(raw,mode) in contents.items()]
                p,raw,mode,kind = records[0]
                if name == 'duplicate': records.append(records[0])
                elif name in ('symlink','hardlink','directory'):
                    records[0] = (p,b'',mode,{'symlink':tarfile.SYMTYPE,'hardlink':tarfile.LNKTYPE,'directory':tarfile.DIRTYPE}[name])
                elif name == 'extra': records.append(('extra',b'x',0o644,tarfile.REGTYPE))
                elif name == 'missing': records.pop()
                elif name == 'hash': records[0] = (p,b'x'*len(raw),mode,kind)
                elif name == 'mode': records[0] = (p,raw,0o600,kind)
                else: records[0] = (p,raw+b'x',mode,kind)
                self.make_tar(name,records)
                with self.assertRaises(ValueError): self.subject.restore(entry,'release')
                self.assertFalse((self.root/entry['directory']).exists())

    def test_conflicts_nonregular_nodes_and_git_route_never_overwrite(self):
        for fault in ('bytes','mode','extra','symlink','fifo'):
            with self.subTest(fault=fault):
                entry,_,contents = self.asset(fault); name = sorted(contents)[0]; path = self.root/entry['directory']/name
                path.parent.mkdir(parents=True); raw,mode = contents[name]
                if fault == 'symlink':
                    target = self.case/'owned-link-target'; target.write_bytes(raw); path.symlink_to(target)
                elif fault == 'fifo': os.mkfifo(path)
                else:
                    path.write_bytes(b'different' if fault == 'bytes' else raw); path.chmod(0o600 if fault == 'mode' else mode)
                    if fault == 'extra': (path.parent/'unknown').write_bytes(b'unknown')
                old = path.lstat()
                with self.assertRaises(ValueError): self.subject.restore(entry,'release')
                now = path.lstat(); self.assertEqual((now.st_ino,now.st_mode,now.st_mtime_ns),(old.st_ino,old.st_mode,old.st_mtime_ns))
        entry,_,_ = self.asset('release-only')
        with self.assertRaisesRegex(ValueError,'release-only'): self.subject.restore(entry,'git')
        self.assertEqual(self.download_calls,[])

    def test_write_failure_retains_only_verified_prefix_and_explicit_resume(self):
        entry,_,contents = self.asset(); real_link = os.link; calls = []
        def fail_second(source,dest):
            self.assertEqual(Path(source).parent,Path(dest).parent,'publication must work across filesystem boundaries')
            calls.append(str(dest))
            if len(calls) == 2: raise OSError('synthetic publication failure')
            return real_link(source,dest)
        with patch.object(self.subject.os,'link',side_effect=fail_second):
            with self.assertRaisesRegex(OSError,'synthetic publication'): self.subject.restore(entry,'release')
        first = self.root/entry['directory']/sorted(contents)[0]; before = first.stat()
        self.assertEqual(first.read_bytes(),contents[sorted(contents)[0]][0]); self.assertFalse((self.root/entry['directory']/sorted(contents)[1]).exists())
        self.assertEqual(self.subject.restore(entry,'release'),1); self.assert_contents(entry,contents)
        self.assertEqual((first.stat().st_ino,first.stat().st_mtime_ns),(before.st_ino,before.st_mtime_ns))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(); parser.add_argument('--out',required=True,type=Path); args = parser.parse_args()
    OUTPUT = args.out.absolute()
    if OUTPUT.resolve() != OUTPUT or os.path.lexists(OUTPUT) or OUTPUT.is_relative_to(HERE.parents[1]):
        raise ValueError('fresh canonical task output outside checkout required')
    OUTPUT.mkdir(mode=0o700)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(LocalRestore)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    (OUTPUT/'summary.json').write_text(json.dumps(dict(scope='local synthetic artifact restore only; no subprocess/network/compiler/runtime',
        tests=result.testsRun,failures=len(result.failures),errors=len(result.errors),reader_optimization=__import__('sys').flags.optimize),indent=2)+'\n')
    raise SystemExit(0 if result.wasSuccessful() else 1)
