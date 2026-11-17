"""Validate generated X.509 identity and compare the bounded public PEM readers."""
from pathlib import Path
import subprocess

from avformat.protocols.check import observer


def validate_material(root, cc, directory, *, returns_size=False, curve=b'prime256v1'):
    work = directory/'materials'
    work.mkdir()
    peers = {mode: observer(root/mode, work/mode, root/'link', cc, Path(__file__).with_name('material_client.c'))
             for mode in ('stock','vive')}

    def perform(mode, op, nk=8192, nc=8192, fp=True, inputs=()):
        files = [work/(mode + '-' + suffix) for suffix in ('key.output','cert.output','fp.output')]
        run = subprocess.run([peers[mode], op, str(nk), str(nc), str(int(fp)), *files, *inputs],
                             capture_output=True, check=True)
        return run.stdout, [p.read_bytes() for p in files]

    def ssl(*command):
        return subprocess.check_output(['openssl', *command], stderr=subprocess.DEVNULL)

    originals = []
    baseline_curve = curve
    for mode in ('stock','vive'):
        status, values = perform(mode, 'gen')
        generated_size = len(values[1].split(b'\0')[0]) if returns_size else 0
        assert status == f'status {generated_size} fingerprint 1\n'.encode(), status
        key, cert = work/(mode+'-private.pem'), work/(mode+'-public.pem')
        for path, data in zip((key,cert), values[:2]):
            path.write_bytes(data.split(b'\0')[0])
            path.chmod(0o600)
        key_public = ssl('pkey', '-in', key, '-pubout')
        assert key_public == ssl('x509', '-in', cert, '-noout', '-pubkey')
        summary = ssl('x509', '-in', cert, '-noout', '-subject','-issuer','-nameopt','RFC2253')
        assert b'subject=CN=lavf' in summary and b'issuer=CN=lavf' in summary, summary
        public_file = work/(mode+'-pubkey.pem')
        public_file.write_bytes(key_public)
        public_info = ssl('pkey','-pubin','-in',public_file,'-text_pub','-noout')
        oid = next(line.split(b': ',1)[1] for line in public_info.splitlines() if line.startswith(b'ASN1 OID: '))
        if baseline_curve is None: baseline_curve = oid
        assert oid == baseline_curve, (mode, oid, baseline_curve)
        digest = ssl('x509', '-in', cert, '-noout', '-fingerprint', '-sha256').strip().split(b'=')[-1]
        assert values[2] == digest
        for days, expected in [(364,0),(366,1)]:
            assert subprocess.run(['openssl','x509','-in',cert,'-checkend',str(days*86400),'-noout'],
                                  stdout=subprocess.DEVNULL).returncode == expected
        originals.append((key,cert))
    cases = [(k,c,nk,nc,fp) for k,c in originals
             for nk,nc,fp in [(8192,8192,True),(0,0,False),(1,1,True),(13,17,True),(128,512,False)]]
    key, cert = originals[0]
    huge = work/'oversized'
    huge.write_text('X'*9000)
    for pair in [(work/'no-key',cert),(key,work/'no-cert'),(cert,cert),(key,key),(huge,cert),(key,huge),
                 (originals[1][0],cert)]:
        cases.append((*pair,8192,8192,True))
    for k,c,nk,nc,fp in cases:
        original = perform('stock','read',nk,nc,fp,(k,c))
        got = perform('vive','read',nk,nc,fp,(k,c))
        assert original == got, (k.name,c.name,nk,nc,original[0],got[0])
    return len(cases)
