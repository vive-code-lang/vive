"""Exercise the registered SFTP URL against an independent, rooted SSH2 server."""
import argparse
import asyncio
import os
from pathlib import Path
import socket
import sys
import tempfile

import asyncssh

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture,observer,verify_callbacks
from avformat.protocols.sftp.build import ROOTS

PAYLOAD=bytes((i*139+31)&255 for i in range(8193))


class Authentication(asyncssh.SSHServer):
    def __init__(self,method,key):
        self.method,self.key=method,key
    def begin_auth(self,user):
        return self.method!='none'
    def password_auth_supported(self):
        return self.method in ('password','both')
    def validate_password(self,user,password):
        return user=='fixture' and password=='example'
    def public_key_auth_supported(self):
        return self.method in ('key','both')
    def validate_public_key(self,user,key):
        return user=='fixture' and key==self.key


def initialize(folder):
    folder.mkdir()
    (folder/'nested').mkdir()
    (folder/'empty').mkdir()
    (folder/'sample').write_bytes(PAYLOAD)
    (folder/'link').symlink_to('sample')
    for item in folder.iterdir():
        os.utime(item,(1750000000,1750000000),follow_symlinks=False)


def run_mode(build,mode,exe,root,authority,env):
    def invoke(*args):
        result=capture([exe,*args],timeout=8,env=env)
        assert result[0]==0,(args[:1],result)
        return result[1]
    uri='sftp://fixture:example@'+authority
    sample=uri+'/sample'
    rows=[invoke(sample,'opt:timeout=1200','r3','c4','r8','e-3','r3','r1','s-3','z0'),
          invoke(uri+'/absent'),invoke(uri+'/link','r5'),invoke('sftp://fixture:wrong@'+authority+'/sample'),
          invoke('sftp://fixture::example@'+authority+'/sample','r7')]
    assert b'read 3 1faa35' in rows[0] and b'seek 8193' in rows[0] and b'read -541478725' in rows[0],rows[0]
    assert b'open -' in rows[1] and b'open -' in rows[3] and b'open 0' in rows[4],rows
    directory=invoke('@dir',uri)
    entries=sorted(line for line in directory.splitlines() if line.startswith(b'entry '))
    assert len(entries)==4 and b'entry sample' in b'\n'.join(entries) and b'end 0 close 0' in directory,directory
    rows.extend((entries,invoke('@dir',uri+'/absent')))
    for opt,suffix,expected in [('opt:truncate=1','new',b'new'),('opt:truncate=0','XY',b'XYw')]:
        observed=invoke(uri+'/target',opt,'write','w'+suffix)
        assert (root/'target').read_bytes()==expected and b'write' in observed,observed
        rows.append(observed)
    rows.append(invoke(uri+'/target','opt:truncate=0','both','s1','wQ','s0','r3'))
    assert (root/'target').read_bytes()==b'XQw',rows[-1]
    ops=[('@move',uri+'/target',uri+'/relocated'),
         ('@move',uri+'/relocated','sftp://another@'+authority+'/nope'),
         ('@delete',uri+'/relocated'),('@delete',uri+'/empty'),('@delete',uri+'/missing')]
    for op in ops:rows.append(invoke(*op))
    assert not (root/'target').exists() and not (root/'relocated').exists() and not (root/'empty').exists()
    assert b'move 0' in rows[-5] and b'move -' in rows[-4] and b'delete -' in rows[-1],rows[-5:]
    cli=build/mode/'ffmpeg'
    copied=capture([cli,'-nostdin','-v','quiet','-f','data','-i',sample,'-map','0','-c','copy','-f','data','pipe:1'],env=env,timeout=10)
    assert copied[0]==0 and copied[1]==PAYLOAD,(copied[0],len(copied[1]))
    written=capture([cli,'-nostdin','-v','quiet','-y','-f','data','-i','pipe:0','-map','0','-c','copy','-f','data',uri+'/cli'],
                    input=PAYLOAD,env=env,timeout=10)
    assert written[0]==0 and not written[1] and (root/'cli').read_bytes()==PAYLOAD,written[0]
    if mode=='vive':
        appended=invoke(uri+'/grow','both','wabc','z0','e-1','r1')
        assert b'seek 3\nseek 2\nread 1 63' in appended,appended
    return rows


async def suite(build,cc):
    verify_callbacks(build,{'libssh':ROOTS})
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);key=asyncssh.generate_private_key('ssh-ed25519')
        host=asyncssh.generate_private_key('ssh-ed25519');bad=asyncssh.generate_private_key('ssh-ed25519')
        for name,obj in [('fixture.key',key),('wrong.key',bad)]:obj.write_private_key(d/name)
        env=dict(os.environ,SSH_AUTH_SOCK=str(d/'no-agent'))
        peers={mode:observer(build/mode,d/mode,build/'link',cc) for mode in ('stock','vive')}
        allrows={m:[] for m in peers}
        for method in ('none','password','key','both'):
            for mode,exe in peers.items():
                root=d/(method+'-'+mode);initialize(root)
                with socket.create_server(('127.0.0.1',0)) as reserved:
                    port=reserved.getsockname()[1]
                authority=f'127.0.0.1:{port}'
                async with asyncssh.listen('127.0.0.1',port,server_factory=lambda:Authentication(method,key.convert_to_public()),
                                           server_host_keys=[host],sftp_factory=lambda ch:asyncssh.SFTPServer(ch,chroot=os.fsencode(root))):
                    if method=='password':
                        results=await asyncio.to_thread(run_mode,build,mode,exe,root,authority,env)
                    else:
                        def authentication():
                            prefix='sftp://fixture'+(':example' if method=='both' else '')+'@'+authority+'/sample'
                            opts=[()] if method=='none' else [('opt:private_key='+str(d/n),) for n in ('fixture.key','wrong.key','absent.key')]
                            out=[]
                            for args in opts:
                                p=capture([exe,prefix,*args,'r3'],env=env,timeout=8);assert p[0]==0,p
                                out.append(p[1])
                            assert b'read 3 1faa35' in out[0],out
                            if method!='none':
                                assert b'open -' in out[2],out
                                assert (b'open 0' if method=='both' else b'open -') in out[1],out
                            return out
                        results=await asyncio.to_thread(authentication)
                allrows[mode].extend(results)
        assert allrows['stock']==allrows['vive'],allrows
        print(f'{len(allrows["stock"])} SFTP histories matched stock across none, password, explicit key and fallback authentication, directory entries, file I/O, seek, rename/delete and both FFmpeg transfers. The checked writer also reported the growing file size.')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path);p.add_argument('--cc',default=os.environ.get('CC','clang'))
    a=p.parse_args();asyncio.run(suite(a.build.resolve(),a.cc))
