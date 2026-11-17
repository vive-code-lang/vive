"""Exercise FFmpeg SMB URLs on a real, local SMB2 share."""
import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
import socket
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture,observer,verify_callbacks
from avformat.protocols.smb.build import ROOTS

PAYLOAD=bytes((i*139+31)&255 for i in range(8193))


def serve(root):
    from impacket.smbserver import SimpleSMBServer
    from impacket.ntlm import compute_lmhash,compute_nthash
    with socket.create_server(('127.0.0.1',0)) as reserve:
        port=reserve.getsockname()[1]
    server=SimpleSMBServer(listenAddress='127.0.0.1',listenPort=port)
    server.setSMB2Support(True)
    server.addShare('MEDIA',str(root),'Vive temporary files',readOnly='no')
    server.addShare('ALT',str(root/'alt'),'Vive second share',readOnly='no')
    server.addCredential('fixture',0,compute_lmhash('example'),compute_nthash('example'))
    print(port,flush=True)
    server.start()


@contextmanager
def share(root):
    proc=subprocess.Popen([sys.executable,__file__,'--serve',root],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    try:
        line=proc.stdout.readline().strip()
        if not line:raise RuntimeError(proc.communicate()[1])
        yield 'smb://fixture:example@127.0.0.1:'+str(int(line))
    finally:
        proc.terminate();proc.wait(timeout=5)


def exercise(build,mode,scratch,cc):
    area=scratch/mode;area.mkdir()
    (area/'nested').mkdir();(area/'empty').mkdir();(area/'alt').mkdir()
    (area/'sample').write_bytes(PAYLOAD);(area/'alt/sample').write_bytes(b'ABCDEF')
    for item in area.iterdir():os.utime(item,(1750000000,1750000000))
    exe=observer(build/mode,scratch/(mode+'-probe'),build/'link',cc)
    def observe(*values):
        rc,out,err=capture([exe,*values],timeout=10)
        assert rc==0,(rc,out,err)
        return out
    with share(area) as server:
        url=server+'/MEDIA';sample=url+'/sample'
        rows=[observe(sample,'opt:timeout=2000','r3','z0','c4','r2','e-3','r3','r1','s-1'),
              observe(url+'/missing'),observe(url+'/sample','opt:workgroup=WORKGROUP','r1')]
        assert b'read 3 1faa35' in rows[0] and b'seek 8193' in rows[0] and b'read -541478725' in rows[0],rows[0]
        assert b'open -' in rows[1] and b'open 0' in rows[2],rows
        directory=observe('@dir',url)
        names=sorted(line.split()[1:3] for line in directory.splitlines() if line.startswith(b'entry '))
        assert any(n[0]==b'sample' for n in names) and b'end 0 close 0' in directory,directory
        sample_info=next(l.split()[1:] for l in directory.splitlines() if l.startswith(b'entry sample '))
        name,kind,permissions,size,modified=sample_info
        assert int(size)==len(PAYLOAD) and int(permissions)>=0 and int(modified)>0,sample_info
        rows.extend((names,sample_info,observe('@dir',url+'/missing')))
        for opt,chunk,expected in [('opt:truncate=1','new',b'new'),('opt:truncate=0','XY',b'XYw')]:
            written=observe(url+'/out',opt,'write','w'+chunk)
            assert (area/'out').read_bytes()==expected,written
            rows.append(written)
        rows.append(observe(url+'/out','opt:truncate=0','both','s1','wQ','s0','r3'))
        assert (area/'out').read_bytes()==b'XQw'
        rows.append(observe('@move',url+'/out',url+'/changed'))
        assert not (area/'out').exists() and (area/'changed').read_bytes()==b'XQw'
        rows.append(observe('@delete',url+'/changed'));assert not (area/'changed').exists()
        rows.append(observe('@delete',url+'/absent'))
        cli=build/mode/'ffmpeg'
        read=capture([cli,'-nostdin','-v','quiet','-f','data','-i',sample,'-map','0','-c','copy','-f','data','pipe:1'],timeout=12)
        assert read==(0,PAYLOAD,b''),(read[0],len(read[1]),read[2])
        write=capture([cli,'-nostdin','-v','quiet','-y','-f','data','-i','pipe:0','-map','0','-c','copy','-f','data',url+'/cli'],input=PAYLOAD,timeout=12)
        assert write==(0,b'',b'') and (area/'cli').read_bytes()==PAYLOAD,write
        if mode=='vive':
            assert b'delete 0' in observe('@delete',url+'/empty') and not (area/'empty').exists()
            grown=observe(url+'/grow','both','wabc','z0','e-1','r1')
            assert b'seek 3\nseek 2\nread 1 63' in grown,grown
            checker=observer(build/mode,scratch/'dual',build/'link',cc,HERE/'dual.c')
            dual=capture([checker,sample,server+'/ALT/sample'],timeout=10)
            assert dual==(0,b'1faa35 414243 c04bd6\n',b''),dual
        return rows


def main():
    if len(sys.argv)>1 and sys.argv[1]=='--serve':
        serve(Path(sys.argv[2]));return
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path);p.add_argument('--cc',default=os.environ.get('CC','clang'));a=p.parse_args()
    build=a.build.resolve();verify_callbacks(build,{'libsmbclient':ROOTS})
    with tempfile.TemporaryDirectory() as t:
        rows=[exercise(build,mode,Path(t),a.cc) for mode in ('stock','vive')]
        assert rows[0]==rows[1],rows
    print('SMB2 file and directory histories, move/delete, seeks, and both native FFmpeg transfers matched stock. Two checked URLs retained independent Samba contexts across close, and directory deletion and file growth succeeded.')
if __name__=='__main__':main()
