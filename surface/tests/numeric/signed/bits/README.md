# Signed numeric bitwise operations

Run the [signed arithmetic tests](../README.md) to replay the [independent histories](CASES.json)
with the [current program](source.vive). The notes below describe the earlier compiler at the cited revisions.

## Earlier qualification

Signed &,|,^ use mathematical sign extension within the admitted carrier and
existing Core word operations. Preserve nominal result guards and eager numeric
operands: -1 OR a fallible expression still evaluates that expression. Literal-1
is a valid mask; U64_MAX does not become signed-1. No~or signedshift permission.

[Contract](CONTRACT.md), [ten independent histories](CASES.json),
[two carrier refusals](NEGATIVES.json) and [receiver](check.py). Freezeb6e5fade5
precedes admission9729ae1b2; lowering and constant operations are unchanged.

[Qualification](QUALIFICATION.json) passes at5c16646d0:10 CLI,20 Reference,
40 pointer and40 actual-header value observations, both emitters/O0/O2. Two
Source carrier refusals and the admitted AND-to-OR fault remain separate; exact
API/oracle unchanged.106 expected statuses,runner/supervisor0. Eager RHS and
nominal trap controls pass. All161 compiled imports unchanged; prebuilt Core
provenance unknown.9 own ELF retired180,224 allocated bytes. [Verified108-member retention](../../../../../docs/research/results/signed-bits-linux.json);
no native theorem, complete deployment/performance or whole-agent gain follows.

The receiver now pins the standalone [C observer](../../../records/native/observer.py)
instead of the frozen record receiver. The extracted factories reproduced all
five saved callers and three pointer headers byte for byte. GCC 14.2 compiled
the retained exports at O0/O2 in both call modes: all 80 native observations
matched the frozen packet and the AND-to-OR mutation still exited 1. This
reuses historical generated C; it is not a current compiler replay. The
refreshed guard now passes the frozen pin checks and reaches Lean artifact
resolution. Full replay still needs a matched Lake build.
