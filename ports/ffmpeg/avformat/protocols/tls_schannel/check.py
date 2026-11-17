"""Run registered Schannel Windows binaries against local TLS and DTLS endpoints."""
import argparse
import select
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shlex
import socket
import ssl
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import verify_callbacks
from avformat.protocols.tls_apple.check import certificates, client, MEDIA
from avformat.protocols.tls_schannel.build import ROOTS


def probe(target, link, source, output, cc):
    cfg=dict(line.split('=',1) for line in (target/'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    names=('avformat','avcodec','avutil')
    libs=[flag for n in names for flag in shlex.split(cfg.get('EXTRALIBS-'+n,''))]
    subprocess.run([cc,'-std=c17','-static','-I',str(target),'-I',str(target/cfg['SRC_PATH']),
                    '-I',str(link),str(source),*(str(target/f'lib{n}/lib{n}.a') for n in names),
                    '-L'+str(link),*libs,'-o',output],check=True)
    return output


def run(launcher, exe, *args, input=None, timeout=20):
    result=subprocess.run([*launcher,exe,*args],input=input,capture_output=True,timeout=timeout,
                          env=dict(os.environ,http_proxy='',no_proxy='*'))
    return result.returncode,result.stdout,result.stderr


def commands(launcher, exe, peer, action, verify):
    def call(uri):
        if action == 'receive':
            args=['-f','data','-i','pipe:0','-map','0','-c','copy','-f','data','-tls_verify',str(verify),uri]
        else:
            args=['-tls_verify',str(verify),'-f','data','-i',uri,'-map','0','-c','copy','-f','data','pipe:1']
        return run(launcher,exe,'-nostdin','-v','error',*args,input=MEDIA if action=='receive' else None)
    rec, received=client(call,peer,action)
    if verify:
        assert not rec[1] if rec[0] else rec[1] == MEDIA, (rec[0],rec[2])
    else:
        assert rec[0]==0 and rec[1]==(MEDIA if action=='send' else b''), (action,rec[0],rec[2])
        if action=='receive': assert received==MEDIA
    return rec[0],rec[1]


def datagram_client(launcher, exe, cert, key, mtu, *, verify_export=False):
    with socket.socket(type=socket.SOCK_DGRAM) as choose:
        choose.bind(('127.0.0.1',0));port=choose.getsockname()[1]
    args=['openssl','s_server','-dtls1_2','-accept',str(port),'-cert',cert,'-key',key,'-quiet','-ign_eof']
    if verify_export: args += ['-use_srtp', 'SRTP_AES128_CM_SHA1_80']
    with tempfile.TemporaryFile() as errors, subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=errors) as peer:
        try:
            deadline=time.monotonic()+5
            while time.monotonic()<deadline:
                with socket.socket(type=socket.SOCK_DGRAM) as check:
                    try:check.bind(('127.0.0.1',port))
                    except OSError:break
                if peer.poll() is not None:raise RuntimeError('OpenSSL DTLS peer exited')
                time.sleep(.01)
            url=f'dtls://127.0.0.1:{port}'
            opts=[] if verify_export else ['opt:tls_verify=0','opt:mtu='+str(mtu),'opt:timeout=2500000','write','wdatagram media']
            res=run(launcher,exe,url,*opts,timeout=12)
            payload=b'application-data\n' if verify_export else b'datagram media'
            if b'write '+str(len(payload)).encode() in res[1]:
                assert select.select([peer.stdout],[],[],5)[0], ('missing peer payload', res)
                assert os.read(peer.stdout.fileno(),len(payload))==payload, res
            return res[0],res[1]
        finally:
            peer.terminate()
            try:peer.communicate(timeout=3)
            except subprocess.TimeoutExpired:peer.kill();peer.communicate()


def server(launcher, exe, work):
    with socket.create_server(('127.0.0.1',0)) as pick:
        port=pick.getsockname()[1]
    win=lambda path: 'Z:'+str(path).replace('/',chr(92)) if launcher and os.name!='nt' else str(path)
    options=['opt:listen=1','opt:tls_verify=0','opt:protocol_whitelist=tls,tcp,file',
             'opt:cert_file='+win(work/'peer.pem'),'opt:key_file='+win(work/'raw.key')]
    proc=subprocess.Popen([*launcher,exe,f'tls://127.0.0.1:{port}',*options,'both','R3','wyes'],
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    received=b''
    try:
        deadline=time.monotonic()+12
        while time.monotonic()<deadline and proc.poll() is None:
            try:
                wire=socket.create_connection(('127.0.0.1',port),timeout=4)
                break
            except ConnectionRefusedError: time.sleep(.02)
        else:
            out,err=proc.communicate(timeout=3)
            assert b'open -' in out,(out,err)
            return proc.returncode,out,received
        ctx=ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        ctx.check_hostname=False
        ctx.verify_mode=ssl.CERT_NONE
        ctx.maximum_version=ssl.TLSVersion.TLSv1_2
        try:
            with wire,ctx.wrap_socket(wire,server_hostname='localhost') as peer:
                peer.sendall(b'abc')
                while len(received)<3:
                    part=peer.recv(3-len(received))
                    if not part: break
                    received+=part
        except (ssl.SSLError,ConnectionError): pass
        out,err=proc.communicate(timeout=8)
        assert proc.returncode==0 and (b'open -' in out or received==b'yes'),(out,err)
        return proc.returncode,out,received
    finally:
        if proc.poll() is None: proc.kill();proc.wait()


def material(launcher, exe, work):
    def execute(kind,key_url=None,cert_url=None,n=8192):
        paths=[work/(exe.stem+'-'+s) for s in ('key','cert','fp')]
        result=run(launcher,exe,kind,str(n),str(n),'1',*[str(windows(p)) for p in paths],
                   *([str(windows(key_url)),str(windows(cert_url))] if key_url else []))
        assert result[0]==0,result
        status=int(result[1].split()[1])
        values=[p.read_bytes() for p in paths]
        return status,values

    def windows(p):
        return 'Z:'+str(p).replace('/','\\') if launcher and os.name!='nt' else p

    cases=[]
    for k,c in [('peer.key','peer.pem'),('invalid','peer.pem'),('peer.key','missing'),('missing','peer.pem')]:
        for cap in (0,32,8192):
            cases.append(execute('read',work/k,work/c,cap))
    generated,values=execute('gen')
    if generated>=0:
        pem,cert=(v.split(b'\0')[0] for v in values[:2])
        cert_out=work/'generated.pem';cert_out.write_bytes(cert)
        key_pub=subprocess.check_output(['openssl','pkey','-pubout'],input=pem,stderr=subprocess.DEVNULL)
        assert key_pub==subprocess.check_output(['openssl','x509','-in',cert_out,'-pubkey','-noout'])
        digest=subprocess.check_output(['openssl','x509','-in',cert_out,'-fingerprint','-sha256','-noout']).strip().split(b'=')[-1]
        assert values[2]==digest
    return cases,generated


def check(build,cc,launcher):
    roots = ROOTS
    if '#define HAVE_SECPKGCONTEXT_KEYINGMATERIALINFO 1' not in (build/'vive/config.h').read_text():
        roots = tuple(root for root in roots if root != 'url_schannel_keys')
    verify_callbacks(build,{'tls_schannel':roots})
    with tempfile.TemporaryDirectory() as name:
        d=Path(name);peer=certificates(d);all_results=[]
        for mode in ('stock','vive'):
            target=build/mode
            obs=probe(target,build/'link',HERE.parent/'observe.c',d/(mode+'-obs.exe'),cc)
            mat=probe(target,build/'link',HERE.parent/'tls_openssl/material_client.c',d/(mode+'-mat.exe'),cc)
            application=target/'ffmpeg.exe'
            wire=[commands(launcher,application,peer,action,v) for action,v in [('send',0),('receive',0),('send',1)]]
            dtls=[datagram_client(launcher,obs,d/'peer.pem',d/'peer.key',mtu) for mtu in (0,1200)]
            results,generated=material(launcher,mat,d)
            host=server(launcher,obs,d)
            exporter=probe(target,build/'link',HERE/'exporter.c',d/(mode+'-export.exe'),cc)
            dtls.append(datagram_client(launcher,exporter,d/'peer.pem',d/'peer.key',0,verify_export=True))
            formatter=probe(target,build/'link',HERE/'material_trace.c',d/(mode+'-format.exe'),cc)
            format_code,formats,errors=run(launcher,formatter)
            assert format_code==0,(format_code,errors)
            all_results.append((wire,dtls,results,generated,host,formats))
        assert all_results[0]==all_results[1], 'Schannel public outputs differed'
        wire,dtls,reads,gen,host,formats=all_results[1]
        imported=[code for code,_ in reads]
        print(f'Certificate import statuses {imported}.')
        print(f'Stock and checked Windows Schannel matched TLS CLI upload/download and verification-enabled client return {wire[2][0]}, TLS server {host[1].decode().strip()!r}, DTLS status by MTU {[x[1].decode().strip() for x in dtls]!r}, {len(reads)} certificate imports and generation result {gen}; {len(formats.splitlines())} Wincrypt PEM/fingerprint traces matched.')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','x86_64-w64-mingw32-gcc'))
    p.add_argument('--launcher',nargs='*',default=[])
    args=p.parse_args();check(args.build.resolve(),args.cc,args.launcher)
