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
    cover('matched', 'sourceEvaluation')
    for root in ('same_words', 'word_alias', 'signed_digest'):
        cover(root, 'renderedExport', CORE / 'bench/derived-keys/keys.vive')
    cover('matched', 'renderedExport')
    cover('smaller_word', 'sourceFramed')
    cover('ranked', 'sourceFramed')
    cover('ranked', 'renderedExport')
    cover('zero_divisor', 'renderedExport')
    cover('shifted_mask', 'sourceFramed')
    cover('shifted_mask', 'sourceEvaluation')
    cover('shift', 'renderedExport')
    cover('position', 'renderedExport')
    cover('below_zero', 'renderedExport')
    generic = HERE / 'generic.vive'
    cover('tagged_u8', 'renderedExport', generic)
    cover('signed_edge', 'sourceProgram', generic)
    cover('twice32', 'sourceFramed', HERE / 'precisions.vive')
    cover('flip_byte', 'sourceFramed', generic)
    cover('swapped_byte', 'sourceFramed', generic)
    cover('sign32', 'sourceFramed', generic)
    cover('signed_pattern', 'sourceProgram', generic)
    cover('bucket_signed', 'sourceProgram', generic)
    cover('shifted', 'sourceFramed', generic)
    cover('bit_at', 'sourceProgram', generic)
    cover('raw_sum', 'sourceFramed', generic)
    cover('uniform', 'sourceFramed', generic)
    cover('selected', 'sourceFramed', generic)
    client = CORE.parent / 'surface/tests/inference/public-numeric-schemes/client_a.vive'
    cover('run_repeat', 'sourceProgram', client)
    cover('run_adjust', 'sourceProgram', client)
    cover('run_adjust', 'sourceFramed', client)
    reads = CORE.parent / 'surface/tests/inference/private-numeric-generics/repeated-read.vive'
    cover('times_three', 'sourceProgram', reads)
    cover('times_three', 'sourceFramed', reads)
    cover('difference', 'sourceProgram', reads)
    for claim in ('renderedWorker', 'renderedExport'):
        cover('step_pair', claim)
        cover('copied_arguments', claim, CORE.parent / 'surface/tests/programs/scalars.vive')
    cover('sha256_compress_words', 'renderedViews', CORE / 'std/sha256_rounds.vive')
    predicate = CORE.parent / 'surface/tests/inference/numeric-predicates/controls/lexical-width.vive'
    cover('run', 'sourceFramed', predicate)
