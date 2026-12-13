# Checked division and remainder

The [program](candidate.vive) traps for a zero divisor or a result
outside the selected domain. The [loop cases](loop-composition/CASES.json)
compare a captured endpoint with a repeated division in a condition.
Run the [word tests](../full-word/README.md) for the current replay.

## Earlier qualification

S-NUMERIC-002 adds `/` and `%` for named nonnegative domains at the existing
multiplicative precedence. Operands run once, left-to-right. Zero divisor traps;
only the selected quotient or remainder receives the Source domain guard.

| Domain 2..U | Result | Unused physical result | Outcome |
| --- | ---: | ---: | --- |
| 2 % 3 | 2 | quotient0 | success |
| 8 / 2 | 4 | remainder0 | success |
| 2 / 3 | 0 | remainder2 | trap |
| 8 % 2 | 0 | quotient4 | trap |

Existing Core divmod uses two distinct fresh temporary words. Clear them to
vacancy before the operation, preserve vacancy on zero refusal, then snapshot
only the selected result, settle scratch and apply its domain guard. No Source
expansion of remainder, numeric default, float/signed interpretation, new ABI or
runtime is added. Existing count/adapter/capacity limits and exact JSON remain.

Both fully constant operands with zero divisor refuse S_CONSTANT. A dynamic
left operand with literal-zero divisor remains admitted and traps after operand
evaluation. Earlier constant/domain/overflow failures and skipped dynamic
branches retain their existing policy.

## Original independent gate

[Contract](CONTRACT.md) `0a0c70dba`, partial Sources `218d799f8`, final
[Sources/manual inputs](CASES.json) `b75c232b4` and [diagnostics](DIAGNOSTICS.md)
`0399ab9ca` precede implementation. The final host refinement places both reads
directly in operator operands; it tests operator order/once, not merely preceding
statement order. The eight-method Source harness is frozen at `2e3ac3001`.

| Original corpus | Reference | Public C native | Rust safe / raw |
| --- | ---: | ---: | ---: |
| 28 arithmetic rows, Core + both Source strategies | 84 | 168 | — |
| Six original-host/capture rows, Core + both strategies | 18 | — | 36 / 36 |

O0/O3 runs pass through 16 clients and 66 object compiles. Fresh pure C pointer
ABI retains its actual trap sentinel; host Rust uses a distinct by-value inactive
carrier. Exact callbacks cover left/right guards, zero and selected-domain traps
on original borrowed Store/Row objects. They prove no native clear/load counts,
getter purity or broad host authority. All six earlier +,-,* Core/API byte pairs
match; this is not another old arithmetic runtime campaign.

Source checks pass54 normal/40 optimized methods (assertion-dependent operation
evidence runs normally only). Host76, Bytes/count30, record98 and unit77 methods
pass normally. The first invocation named a nonexistent test module; corrected
commands pass. The first baseline comparison helper tried JSON serialization of
bytes and stopped before Core/Reference/builds; direct byte equality fixes only
that harness. Original attempts remain retained. No Source/math/trace or
production repair was needed.

## Separate informed loop composition

Two frozen historical count-study division refusals now become explicit Source
positives; their original JSON/forecasts remain unchanged. The [informed packet](loop-composition/CASES.json)
`1f9de57dc` freezes16 new finite expectations after integration, before their
execution. Twelve observations use the two unchanged old Sources; four use a
new repeated-condition while loop. This is separate from the original28/six.

The [actual CLI replay](loop-composition/replay.py) passes16 Reference and16 O0
standalone-native observations at `d4876f408`, including branch skipping,
endpoint/zero traps and repeated divmod scratch use. It adds no new handwritten
Core control or count-domain expansion. Raw standalone Core observation JSON
keeps its existing protocol; status/active words are checked without inventing a
caller result pointer.

## Replay and limits

[Runtime](runtime.py), [observer](observer.rs.in) and [saved reader](review_saved.py)
retain original-corpus scope. Exact producers, first failures, working code,
Core/C/Rust, tapes/reports and separate informed sources are retained in the
verified release linked below. Portable helper path edits add no new execution.
Saved normal/optimized inspection passes; unused-result false traps, zero false
success and reordered callbacks refuse in both modes.

All82 original runtime outputs retired45,289,128 summed logical bytes; all16
informed CLI binaries retired353,792 bytes. Allocated blocks were not measured.
No Cargo/new Core build; shared roughly2GiB Lean cache stays for active consumers.
Core source/ABI/review lock is unchanged. Native refinement, broader resources,
performance/deployment parity and whole-agent minimum2× remain open.

[Verified release retention](EVIDENCE-20261112.md) preserves these exact producing runs.
