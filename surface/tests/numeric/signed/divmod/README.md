# Checked signed division and remainder

Run the [signed arithmetic tests](../README.md) to replay the [independent histories](CASES.json)
with the [current program](source.vive). The notes below describe the earlier compiler at the cited revisions.

## Earlier qualification

Signed quotient truncates toward zero; remainder follows the dividend. Only the
selected Source result is checked: minimum/-1 quotient traps, while minimum%-1
is valid0. The unused internal quotient is not a Source intermediate. Both Core
temporary destinations settle before later Source guards, including errors.

[Contract](CONTRACT.md), [15 independent histories](CASES.json),
[two static zero refusals](NEGATIVES.json), [prior Source adoption](ADOPTION.json)
and [receiver](check.py). Packetab7d7205a precedes implementation95fc70c4c.

[Qualification](QUALIFICATION.json) passes at7c13df9ed:15 mathematical CLI,
30 raw-word Reference,60 pointer and60 actual-header value-root observations,
both emitters/O0/O2. Two staticzero refusals and an admitted wrong-remainder-sign
fault remain separate; exact API/oracle unchanged.116 expected command statuses,
runner/supervisor0. All161 compiled project imports unchanged; prebuilt Core
build provenance unknown. Nine owned ELF outputs retired180,224 allocated bytes.
[Verified100-member retention](../../../../../docs/research/results/signed-divmod-linux.json)
passes download/restore/savedinspection; no native theorem or deployment/token gain.

Unsigned emission controls remain exact. Root numeric-control old minimum
receipts and Corestd wrapped quotient remain their own contracts. Signed bits,
shifts and compound profiles retain their separate obligations.

The current receiver pins the standalone [C observer](../../../records/native/observer.py),
the live stack helper and the Reference reader. The observer reproduced
five archived callers and three pointer headers byte for byte. GCC 14.2
compiled the retained exports at O0/O2 in both call modes. All 120 native
observations matched, and the wrong-remainder-sign consumer exited 1 as
expected. The refreshed receiver passes the frozen pins and reaches Lean
artifact resolution. This checks historical generated C, not a replay of
the current compiler; that replay needs a matched Lean build.
