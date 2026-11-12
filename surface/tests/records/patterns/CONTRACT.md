# Proposal: refutable bindings of copyable record payloads

Reuse existing pattern syntax for closed copyable record payloads:
`Ok(row) := expression else { ... }`, `Err(fault) := expression else { ... }`,
and contextual named alternatives such as `Produced(prefix,row,tail)`.
No new grammar, qualified named-pattern lookup, nested pattern or implicit
record-field destructuring is added. Existing parenthesized record bindings
remain available after a record payload is captured.

A pattern checks one statically known Result/named-outcome contract. Arity is
logical: Ok/Err each has one payload, and named arms retain zero-to-three logical
fields even when a field is a multi-word record. Each selected scalar/record
binding has its exact canonical nominal type; no structural conversion or
field/constructor-name guessing. Imported sums use existing contextual variant
lookup, not a new qualified-pattern syntax. Existing constructor/function
collision rules and private visibility remain unchanged.

Evaluate RHS once and completely before publishing new bindings. Match the
selected tag, then snapshot all requested fields; `_` may repeat and discards
only copyable values. A later mutation of the original outcome, bound record or
helper parameter cannot mutate another saved binding. Code0/all-zero record
errors remain selected errors, not success/absence. A producer/payload guard trap
is a trap and must not run the fallback or publish partial payload/caller output.

Preserve the established terminal fallback rule: every path returns or leaves
an enclosing loop, as currently admitted. RHS and fallback see only earlier
scope; new names enter the enclosing block only on success. Duplicate/current-
scope declarations and out-of-scope use keep their existing refusals. No
fallthrough fallback, alternate-payload binding or implicit error recovery.

This gate covers copyable record leaves only, including existing mixed named
arms and structured Result errors. Owning/VariantCall outcomes, owner/loan/host/
generic fields and broad failure-scope/using/resource composition remain
excluded. Existing separate-function composition rules are not loosened.
Signatures/API/native Source-only classifications are unchanged: scalar bodies
may use these bindings; public compound native entries still refuse S_ENTRY.
Record/sum/domain context remains complete, ordered, canonical and JSON-safe.

After Root adoption, freeze a small candidate/ordinary-match control cohort:

- Result Ok(record), Err(Fault0), mixed scalar/record and two-record named arms,
  typed helper copies, matched/nonmatched alternatives and status-sensitive scores.
- Payload snapshots after resetting the original/bound values; chosen/skipped
  record guards and unchanged output sentinels; exact logical field types/arity.
- Duplicate names versus repeated `_`, terminal-else and loop/same-block scope
  refusals, unresolved/mismatched nominal input, retained qualified-pattern and
  owning/using exclusions. Reuse earlier values only with explicit replay labels.

RHS-once is normative. Pure scalar results/emitted text are not a runtime call-
count proof; reuse an actually admitted observable actor only if already available,
otherwise keep that actor qualification separate without widening resource scope.
No raw-padding framework or universal native theorem is needed for this gate.

Compatibility inventory: #341 N06-record-payload-scalar-pattern and #343
N09-mixed-record-scalar-pattern currently forecast S_UNSUPPORTED. Preserve those
Sources/CASE bytes when deliberately promoting them to admission reuse; do not
present them as new blind cases or silently rewrite historical diagnostics.
Existing scalar pattern fixtures and terminal rules remain controls.

Proposal only: no Sources/harness/implementation before Root selects. No compiler
reads, target outputs, research, builds, shared writes or commits. This reduces
match scaffolding; whole-agent token/performance gains remain unmeasured.
