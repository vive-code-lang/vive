"""Check evaluation of a refined integer read from a slot."""
import json
import subprocess

from check import SOURCE, VIVE


if __name__ == '__main__':
    proof, = json.loads(subprocess.check_output([VIVE, 'coverage', SOURCE, 'slot_value']))['exports']
    evaluation = proof['proofs']['sourceEvaluation']
    assert evaluation['status'] == 'proved', evaluation
