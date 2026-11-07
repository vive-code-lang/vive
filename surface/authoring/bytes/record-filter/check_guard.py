"""Controlled source/ELF guard checks; no compiler or native program is run."""
import ast
import os
from pathlib import Path
import stat
import subprocess
import tempfile


def main():
    source=Path(__file__).with_name('qualify.py')
    tree=ast.parse(source.read_bytes());top={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
    guard=next(n for n in top['main'].body if isinstance(n,ast.FunctionDef) and n.name=='guard')
    subset=ast.Module(body=[top[n] for n in ('need','blob','identity','snap','git')]+[guard],type_ignores=[])
    with tempfile.TemporaryDirectory(prefix='vive-byte-guard-') as name:
        root=Path(name);out=root/'out';out.mkdir();tracked=root/'source.py';tracked.write_text('value=1\n');(root/'.gitignore').write_text('/out/\n');(root/'empty').mkdir()
        def command(*args):return subprocess.check_output(['git',*args],cwd=root,stderr=subprocess.PIPE)
        command('init','-q');command('add','source.py','.gitignore');command('-c','user.name=GuardFixture','-c','user.email=guard@example.invalid','commit','-qm','test(guard): seed controlled source')
        ns=dict(ROOT=root,Path=Path,os=os,stat=stat,subprocess=subprocess,__builtins__=__builtins__)
        import hashlib
        ns['hashlib']=hashlib;exec(compile(subset,str(source),'exec'),ns)
        binary=out/'owned.bin';binary.write_bytes(b'\x7fELF controlled bytes, never executed\n');binary.chmod(0o700)
        ns.update(pin=command('rev-parse','HEAD').decode().strip(),out=out,binaries=[ns['snap'](binary)],protected={},tools={})
        check=ns['guard'];check();check(binary);refused=0
        def reject(action,cause):
            nonlocal refused
            try:action()
            except ValueError as error:
                if cause not in str(error):raise
                refused+=1
            else:raise ValueError('missing controlled refusal: '+cause)
        tracked.write_text('value=2\n');reject(check,'tracked source');reject(lambda:check(binary),'tracked source');tracked.write_text('value=1\n')
        # A pre-existing empty directory matters: tracked-parent-only inventories miss it.
        extra=root/'empty/shadow.py';extra.write_text('new import\n');check(binary);reject(check,'sampled untracked');extra.unlink()
        saved=binary.stat();original=binary.read_bytes();binary.write_bytes(b'\x7fELF changed bytes, never executed!!\n');os.utime(binary,ns=(saved.st_atime_ns,saved.st_mtime_ns));reject(lambda:check(binary),'ELF changed')
        binary.write_bytes(original);os.utime(binary,ns=(saved.st_atime_ns,saved.st_mtime_ns));reject(lambda:check(binary),'ELF changed')
        # Restoration cannot reset ctime; rebaseline only in this disposable test fixture.
        ns['binaries']=[ns['snap'](binary)];check(binary)
        duplicate=ns['binaries'][0].copy();ns['binaries'].append(duplicate);reject(lambda:check(binary),'exact completed');ns['binaries'].pop()
        command('-c','user.name=GuardFixture','-c','user.email=guard@example.invalid','commit','--allow-empty','-qm','test(guard): advance controlled HEAD');reject(check,'HEAD');reject(lambda:check(binary),'HEAD')
        if refused!=8:raise ValueError('incomplete guard controls')
    print('passed8controlled guard refusals; full/native positive gates pass; no target execution')


if __name__=='__main__':main()
