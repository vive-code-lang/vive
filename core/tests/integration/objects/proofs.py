"""Check the source proof for object loans and byte images."""
import json
import subprocess

from check import SOURCE, STORAGE, VIVE


if __name__ == '__main__':
    for source, entry in ((STORAGE, 'loan_items'), (STORAGE, 'selected_operand'),
                          (SOURCE, 'images'), (SOURCE, 'exchange_image')):
        report, = json.loads(subprocess.check_output([VIVE, 'coverage', source, entry]))['exports']
        proof = report['proofs']['sourceFramed']
        assert proof['status'] == 'proved', (entry, proof['firstUnsupported'])
