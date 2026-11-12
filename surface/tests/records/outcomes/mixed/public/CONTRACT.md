# Proposal: closed public mixed named-outcome Source contracts

Extend the admitted private mixed slice across modules. A public named outcome
may have zero to three logical scalar/Bool/record fields per arm. Every referenced
record/domain must have a closed public contract; record field/acyclicity rules
are unchanged. Records count once for logical arity, while their full checked
leaf widths determine bounded private storage. No larger logical-field cap or
new layout allowance is proposed.

Explicit public helper inputs/results containing such an outcome are
`surface_only`; native entry refuses S_ENTRY on either side. Importers may use
qualified record construction and existing contextual named constructors, stored
values, copies, wholeassignment,
forwarding, exhaustive match and scalar/child-record snapshots. This adds no
nested outcomes, record errors, mixed Result payload, outcome-in-record, owner/
loan/host/generic field, Core prototype or record-payload scalar pattern binding.
Named outcomes still use match; `?` is not generalized beyond existing Result
rules. Private helpers/types/constructors remain private.

Public scalar wrappers and scalar Result/native schemas keep their existing ABI.
Body use of a mixed outcome does not make a scalar signature Source-only. All
record-bearing interfaces remain Source-only; publishing a logical sum schema
must not imply a native tagged-record carrier. Existing aggregate/source/slot
budgets apply before expansion. No public offsets, raw carriers or new framework.

API sums retain ordered logical payload nominal names; records and domains close
transitively with canonical import identities. Default API follows the existing
public-sum export policy, including unused public mixed declarations. Selected
scalar APIs omit body-only record/sum dependencies, and historical scalar/private
default policies remain unchanged. Context includes the same logical dependency
closure, keeps its existing signature representation and must serialize to JSON.
Unused exported declarations and direct Checked must enforce public closure;
private payload/domain exposure remains S_VISIBILITY.

After Root adoption, use one two-module producer/helper/scalar-consumer pair.
Reuse #343 status histories/weights rather than invent another value matrix.
Two public record nominals Left and Right can share identical Small/Bool fields,
with different values/flags in Compared(Left,Right) and Trio(Left,Mark,Right).
This preserves previous numeric policies while making record swaps a static
nominal error. Produced(Mark,Left,Bool) retains the scalar-before/after-record
layout discriminator. A small representative replay cohort can include empty/
error0, asymmetric mixed arms, copies/resets and chosen/skipped guard traps.

Independent controls should cover:

- Public dependency closure/private access, including unused sum declarations;
  foreign same-shaped record/sum and same-range scalar nominal mismatches.
- Source-only helper metadata/native S_ENTRY; unchanged native scalar/scalar-
  Result wrappers; logical constructor/match arity and current three-field cap.
- Ordered field snapshots through public calls and matching, JSON closure and
  existing width-limit/excluded Core/nested/outcome-field boundaries.

Use existing diagnostic conventions, including S_ARITY for constructor arity
and the reviewed existing S_MATCH for match binding arity. Scalar observations
cannot directly certify all inactive padding or a native correctness theorem.
No new call-count or token/performance claim follows from replayed values.

Compatibility adoption is deliberate: #342 N07 and #343 N07 keep their frozen
public-mixed S_UNSUPPORTED forecasts/Sources. Newly closed public versions become
Source-admission/metadata positives; any record-bearing helper native entry still
refuses S_ENTRY. Label these reused/adopted controls, not new blind cases, and
never silently rewrite the old CASES or private #343 diagnostic corrections.

Proposal only: no Sources/harness/implementation until Root selects. No compiler
reads/research/execution, builds, shared writes or commits.
