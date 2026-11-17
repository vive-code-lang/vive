"""Exercise the registered Mbed TLS TLS, DTLS, external socket, and PEM APIs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import errno
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.tls.check import cli_copy, PAYLOAD
from avformat.protocols.tls_apple.check import certificates, client, MEDIA
from avformat.protocols.tls_mbedtls.build import ROOTS, SECRET
from avformat.protocols.tls_openssl.check import refusal


def paired(server, client_exe, scheme, secure, opts):
    transport=socket.SOCK_STREAM if scheme=='tls' else socket.SOCK_DGRAM
    with socket.socket(socket.AF_INET,transport) as free:
        free.bind(('127.0.0.1',0));port=free.getsockname()[1]
    env=dict(os.environ,http_proxy='',no_proxy='*')
    with ThreadPoolExecutor(1) as pool:
        listening=pool.submit(capture,[server,'server',scheme,str(port),str(int(secure)),*opts],env=env,timeout=15)
        deadline=time.monotonic()+8
        while time.monotonic()<deadline:
            if listening.done():
                raise AssertionError(('listener failed',scheme,listening.result()))
            with socket.socket(socket.AF_INET,transport) as test:
                try:test.bind(('127.0.0.1',port))
                except OSError as exc:
                    if exc.errno==errno.EADDRINUSE:break
                    raise
            time.sleep(.01)
        else:raise AssertionError(('listener did not start',scheme))
        outgoing=capture([client_exe,'client',scheme,str(port),str(int(secure))],env=env,timeout=15)
        received=listening.result()
    for result in (received,outgoing):
        assert result[0]==0 and b'status 2 ' in result[1] and b'matched 1 ' in result[1],(scheme,secure,received,outgoing)
        assert f'retained {int(scheme=="external")}'.encode() in result[1],result
        if secure:assert b'exporter 0 ' in result[1],result
    assert b'empty -' in outgoing[1],outgoing
    return received,outgoing


def material(build,cc,work,cert,key):
    source=HERE.parent/'tls_openssl/material_client.c'
    apps={mode:observer(build/mode,work/(mode+'-material'),build/'link',cc,source) for mode in ('stock','vive')}
    def perform(mode,op,nk,nc,inputs=(),fingerprint=True):
        files=[work/(mode+'-'+str(i)) for i in range(3)]
        trace=capture([apps[mode],op,str(nk),str(nc),str(int(fingerprint)),*files,*inputs],timeout=10)
        assert trace[0]==0,(mode,op,trace[:1],trace[2])
        return trace[1],tuple(p.read_bytes() for p in files)
    def digest(pem):
        return subprocess.check_output(['openssl','x509','-in',pem,'-fingerprint','-sha256','-noout']).strip().split(b'=')[-1]
    observed=0
    # Mbed TLS's original reader assigns only its local pointers and gives
    # the parser the caller's capacity. Small and unsuccessful reads are safe
    # to compare directly. Full reads are checked against their actual inputs.
    for nk,nc,inputs in [(1,1,(key,cert)),(0,5,(key,cert)),(600,10,(key,cert)),
                         (8192,8192,(work/'absent',cert)),(8192,8192,(key,work/'absent'))]:
        original=perform('stock','read',nk,nc,inputs);actual=perform('vive','read',nk,nc,inputs)
        assert original==actual and b'status -' in actual[0],(original[0],actual[0])
        observed+=1
    keytext,certtext=key.read_bytes(),cert.read_bytes()
    for nk,nc,fp in [(len(keytext)+1,len(certtext)+1,True),(8192,8192,True),(8192,8192,False)]:
        status,(k,c,f)=perform('vive','read',nk,nc,(key,cert),fp)
        assert status==f'status 0 fingerprint {int(fp)}\n'.encode() and k.split(b'\0')[0]==keytext and c.split(b'\0')[0]==certtext
        assert f==(digest(cert) if fp else b'')
        observed+=1
    status,(k,c,f)=perform('vive','gen',8192,8192)
    assert status==b'status 0 fingerprint 1\n',status
    private,public=work/'ephemeral.key',work/'ephemeral.pem'
    for name,contents in ((private,k),(public,c)):
        name.write_bytes(contents.split(b'\0')[0]);name.chmod(0o600)
    pubkey=subprocess.check_output(['openssl','pkey','-in',private,'-pubout'],stderr=subprocess.DEVNULL)
    assert pubkey==subprocess.check_output(['openssl','x509','-in',public,'-pubkey','-noout'])
    assert f==digest(public)
    details=subprocess.check_output(['openssl','x509','-in',public,'-noout','-subject','-issuer','-nameopt','RFC2253'])
    assert b'subject=CN=lavf' in details and b'issuer=CN=lavf' in details
    for n,status in ((364,0),(367,1)):
        assert subprocess.run(['openssl','x509','-in',public,'-noout','-checkend',str(n*86400)],stdout=subprocess.DEVNULL).returncode==status
    for mode in apps:
        status,unused=perform(mode,'gen',1,1)
        assert b'status -' in status,status
        observed+=1
    return observed+1


def cli(ffmpeg, peer, writing):
    def invoke(url):
        if writing:args=['-f','data','-i','pipe:0','-map','0','-c','copy','-f','data',url]
        else:args=['-f','data','-i',url,'-map','0','-c','copy','-f','data','pipe:1']
        return capture([ffmpeg,'-nostdin','-v','quiet',*args],input=MEDIA if writing else None,timeout=15,
                       env=dict(os.environ,http_proxy='',no_proxy='*'))
    record,received=client(invoke,peer,'receive' if writing else 'send')
    assert record[0]==0 and (received if writing else record[1])==MEDIA,(record[0],len(record[1]),len(received))
    return record,received


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang'));p.add_argument('--srtp',action='store_true')
    args=p.parse_args();build=args.build.resolve()
    verify_callbacks(build,{'tls_mbedtls':ROOTS+(SECRET if args.srtp else ())})
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp);python_peer=certificates(d)
        cert,key=d/'peer.pem',d/'peer.key'
        peers={mode:observer(build/mode,d/mode,build/'link',args.cc,HERE/'peer.c') for mode in ('stock','vive')}
        old=observer(build/'stock',d/'old-ssl-peer',build/'link',args.cc,HERE.parent/'tls_openssl/peer.c')
        new=observer(build/'vive',d/'new-ssl-peer',build/'link',args.cc,HERE.parent/'tls_openssl/peer.c')
        tests=0
        for scheme in ('tls','dtls','external'):
            for use in ((False,True) if scheme!='tls' and args.srtp else (False,)):
                files=('cert_file='+str(cert),'key_file='+str(key))
                options=[files]
                if scheme!='tls':options.append(('cert_pem='+cert.read_text(),'key_pem='+key.read_text()))
                for opts in options:
                    baseline=paired(peers['stock'],peers['stock'],scheme,use,opts)
                    for a,b in [('stock','vive'),('vive','stock'),('vive','vive')]:
                        assert paired(peers[a],peers[b],scheme,use,opts)==baseline,(scheme,a,b)
                        tests+=1
        # Exercise freshly generated listener credentials without depending on
        # uninitialized stack tail bytes in the original Mbed TLS backend.
        paired(peers['vive'],peers['vive'],'tls',False,())
        material_count=material(build,args.cc,d,cert,key)
        for opts in ((),('cert_file='+str(d/'absent'),),('key_file='+str(d/'absent'),),('ca_file='+str(d/'invalid'),)):
            assert refusal(old,opts)==refusal(new,opts),opts
        assert cli(build/'stock/ffmpeg',python_peer,True)==cli(build/'vive/ffmpeg',python_peer,True)
        for mode in peers:
            assert cli_copy(build/mode/'ffmpeg',python_peer)==(0,PAYLOAD)
        # Keep the peer transport open after its close_notify. A second read
        # sees the already delivered EOF and lets the peer finish shutdown.
        assert cli_copy(build/'vive/ffmpeg',python_peer,peer_wait=True)==(0,PAYLOAD)
        print(f'{tests} mixed Mbed TLS TLS/DTLS/external UDP pairs, four refused sessions, both FFmpeg stream directions, a generated listener and {material_count} bounded public material cases passed. DTLS-SRTP enabled: {args.srtp}.')
if __name__=='__main__':main()
