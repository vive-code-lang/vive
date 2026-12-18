"""Reopen the source and byte-loan proofs for selected places."""
import json
import subprocess

from check import COPIES, CORE, SOURCE, VIVE


def prove(source, name, *extra):
    report = json.loads(subprocess.check_output([VIVE, 'coverage', source, name]))
    proofs = report['exports'][0]['proofs']
    for claim in ('sourceFramed', *extra):
        proof = proofs[claim]
        assert proof['status'] == 'proved', (name, claim, proof['firstUnsupported'])
    return proofs


if __name__ == '__main__':
    prove(SOURCE, 'advance_segment')
    prove(SOURCE, 'read_row')
    prove(SOURCE, 'selected_code', 'sourceEvaluation', 'nativeBounds')
    prove(SOURCE, 'saved_code', 'sourceEvaluation', 'nativeBounds')
    prove(SOURCE, 'count_lent', 'sourceEvaluation', 'nativeBounds')
    for name in ('read_lent', 'lend_copy', 'indexed_lent', 'yielded_copy', 'checked_limit', 'limited', 'limited_frame'):
        prove(SOURCE, name, 'sourceEvaluation', 'nativeBounds')
    prove(SOURCE, 'projected_lent', 'sourceEvaluation', 'nativeBounds')
    prove(SOURCE, 'marked_code', 'sourceEvaluation', 'nativeBounds')
    prove(SOURCE, 'read_selected', 'byteOrigins', 'byteAuthority', 'nativeBounds')
    prove(CORE.parent / 'surface/spec/examples/observations.vive', 'skip', 'byteOrigins', 'byteAuthority', 'nativeBounds')
    prove(COPIES, 'last_repeated', 'renderedFills')
    prove(CORE / 'std/tests/collections/indices.vive', 'main', 'serviceWorker', 'renderedFills')
    # The ordered cursor unpacks a local whose places declaration names an imported KeyValue.
    prove(CORE / 'bench/packed-bytes/probe.vive', 'prefix_map')
    for name in ('assembled', 'prefixes', 'read_grid', 'read_cell'):
        proofs = prove(SOURCE, name, 'octetLoans', 'byteOrigins', 'byteAuthority', 'nativeBounds')
        if name in ('assembled', 'prefixes'):
            assert proofs['renderedObjects']['status'] == 'proved', name
        assert 'Vive.Core.Reference.OctetLifetime.issueShared' in proofs['octetLoans']['theorems'], name
