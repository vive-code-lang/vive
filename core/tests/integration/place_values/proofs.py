"""Reopen the source and byte-loan proofs for selected places."""
import json
import subprocess

from check import COPIES, SOURCE, VIVE


def prove(source, name, *extra):
    report = json.loads(subprocess.check_output([VIVE, 'coverage', source, name]))
    proofs = report['exports'][0]['proofs']
    for claim in ('sourceFramed', *extra):
        proof = proofs[claim]
        assert proof['status'] == 'proved', (name, claim, proof['firstUnsupported'])
    return proofs


if __name__ == '__main__':
    prove(SOURCE, 'read_row')
    prove(COPIES, 'last_repeated')
    for name in ('assembled', 'prefixes', 'read_grid'):
        proofs = prove(SOURCE, name, 'octetLoans', 'byteOrigins', 'byteAuthority', 'nativeBounds')
        assert 'Vive.Core.Reference.OctetLifetime.issueShared' in proofs['octetLoans']['theorems'], name
