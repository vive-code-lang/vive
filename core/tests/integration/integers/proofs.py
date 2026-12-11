"""Check refined slot reads and the framed signed guard."""
import json
import subprocess

from check import SOURCE, VIVE


def cover(name, claim):
    report, = json.loads(subprocess.check_output([VIVE, 'coverage', SOURCE, name]))['exports']
    proof = report['proofs'][claim]
    assert proof['status'] == 'proved', (name, proof)


if __name__ == '__main__':
    cover('slot_value', 'sourceEvaluation')
    cover('next_step', 'sourceFramed')
