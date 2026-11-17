"""Cross-connect the GnuTLS backend using the common FFmpeg TLS consumer probes."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import observer, verify_callbacks
from avformat.protocols.tls_apple.check import certificates, client, MEDIA
from avformat.protocols.tls_openssl.check import paired, refusal
from avformat.protocols.tls_openssl.material_check import validate_material
from avformat.protocols.tls_gnutls.build import ROOTS

PEER = HERE.parent/'tls_openssl/peer.c'


def cli_transfer(ffmpeg, peer, reading):
    def run(uri):
        if reading:
            args = ['-tls_verify','0','-f','data','-i',uri,'-map','0','-c','copy','-f','data','pipe:1']
        else:
            args = ['-f','data','-i','pipe:0','-map','0','-c','copy','-f','data','-tls_verify','0',uri]
        proc = subprocess.run([ffmpeg,'-nostdin','-v','error',*args],input=None if reading else MEDIA,
                              capture_output=True,timeout=15,env=dict(os.environ,http_proxy='',no_proxy='*'))
        return proc.returncode, proc.stdout, proc.stderr
    record, received = client(run, peer, 'send' if reading else 'receive')
    assert record == (0, MEDIA if reading else b'', b''), (record[0],record[2])
    if not reading: assert received == MEDIA


def check(build, cc):
    verify_callbacks(build, {'tls_gnutls':ROOTS})
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        python_peer = certificates(work)
        modes = ('stock','vive')
        peers = {mode:observer(build/mode,work/mode,build/'link',cc,PEER) for mode in modes}
        materials = validate_material(build,cc,work,returns_size=True,curve=None)
        comparisons = 0
        disk = ('cert_file='+str(work/'peer.pem'), 'key_file='+str(work/'peer.key'))
        memory = ('cert_pem='+(work/'peer.pem').read_text(), 'key_pem='+(work/'peer.key').read_text())
        for scheme in ('tls','dtls','external'):
            # cert_pem/key_pem belong to the DTLS option class. Ordinary TLS
            # accepts paths or generates a fresh ECDSA server identity.
            choices = (disk,) if scheme == 'tls' else ((), disk, memory)
            client_opts = ('verifyhost=localhost',) if scheme == 'external' else ()
            for creds in choices:
                expect = paired(peers['stock'],peers['stock'],scheme,creds,client_opts)
                for server, reader in [('vive','vive'),('stock','vive'),('vive','stock')]:
                    got = paired(peers[server],peers[reader],scheme,creds,client_opts)
                    assert got == expect,(scheme,server,reader)
                    comparisons += 1
        # The distro's GnuTLS security profile rejects its own generated
        # P-224 identity for stream TLS. Both builds expose that peer failure.
        original = paired(peers['stock'], peers['stock'], 'tls', success=False)
        assert paired(peers['vive'], peers['vive'], 'tls', success=False) == original
        # An external socket already names its peer at the transport level.
        # There is no hostname for SNI unless the caller supplies verifyhost.
        paired(peers['vive'], peers['vive'], 'external', disk)
        trusted = ('tls_verify=1','ca_file='+str(work/'trusted.pem'),'verifyhost=localhost')
        for server, reader in [('stock','stock'),('vive','vive')]:
            paired(peers[server],peers[reader],'tls',disk,trusted)
        # Plain peers and refused identity combinations are compared by exact FFmpeg error.
        for opts in ((), ('cert_file='+str(work/'missing'), 'key_file='+str(work/'peer.key')),
                     ('key_file='+str(work/'missing'),)):
            assert refusal(peers['stock'],opts) == refusal(peers['vive'],opts)
        for option in ('ca_file='+str(work/'unrelated.pem'), 'verifyhost=wrong.invalid'):
            records=[]
            for mode in modes:
                def run(uri):
                    exe=work/(mode+'-observer')
                    if not exe.exists(): observer(build/mode,exe,build/'link',cc)
                    args = [exe,uri,'opt:protocol_whitelist=file,tls,tcp','opt:tls_verify=1',
                            'opt:ca_file='+str(work/'trusted.pem'), 'opt:'+option]
                    proc=subprocess.run(args,env=dict(os.environ,http_proxy='',no_proxy='*'),timeout=15,capture_output=True)
                    return proc.returncode,proc.stdout,proc.stderr
                records.append(client(run,python_peer,'deny')[0])
            assert records[0]==records[1] and b'open -' in records[0][1], records
        for mode in modes:
            cli_transfer(build/mode/'ffmpeg',python_peer,True)
            cli_transfer(build/mode/'ffmpeg',python_peer,False)
        print(f'{comparisons} cross-build TLS/DTLS pairs, two verified handshakes, five refusals, {materials} PEM reader cases and both FFmpeg stream directions passed. Fresh identities verified independently.')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang'))
    args=p.parse_args()
    check(args.build.resolve(),args.cc)
