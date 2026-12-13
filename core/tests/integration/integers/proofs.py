"""Check refined slot reads, signed guards and specialized integer expressions."""
import json
import subprocess

from check import CORE, HERE, SOURCE, VIVE


def cover(name, claim, source=SOURCE):
    report, = json.loads(subprocess.check_output([VIVE, 'coverage', source, name]))['exports']
    proof = report['proofs'][claim]
    assert proof['status'] == 'proved', (name, proof)


if __name__ == '__main__':
    cover('slot_value', 'sourceEvaluation')
    cover('next_step', 'sourceFramed')
    cover('zero_divisor', 'renderedExport')
    cover('signed_edge', 'sourceProgram', HERE / 'generic.vive')
    cover('flip_byte', 'sourceFramed', HERE / 'generic.vive')
    cover('signed_pattern', 'sourceProgram', HERE / 'generic.vive')
    cover('bucket_signed', 'sourceProgram', HERE / 'generic.vive')
    client = CORE.parent / 'surface/tests/inference/public-numeric-schemes/client_a.vive'
    cover('run_repeat', 'sourceProgram', client)
    cover('run_adjust', 'sourceProgram', client)
    cover('run_adjust', 'sourceFramed', client)
    reads = CORE.parent / 'surface/tests/inference/private-numeric-generics/repeated-read.vive'
    cover('times_three', 'sourceProgram', reads)
    cover('difference', 'sourceProgram', reads)
    predicate = CORE.parent / 'surface/tests/inference/numeric-predicates/controls/lexical-width.vive'
    cover('run', 'sourceFramed', predicate)
