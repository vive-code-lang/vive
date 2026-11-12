# Proposal: private mixed copyable named-outcome payloads

Recommend private named sums whose alternatives contain **zero to three logical
payload fields**, each an existing scalar/Bool or closed copyable record. This
adds record-plus-scalar and record-plus-record arms without a bespoke envelope
record declaration. A record counts as one logical field even when it contains
several scalar leaves. Result success remains one record/scalar; record errors,
nested outcomes, outcome-in-record, owners/loans/host/generic payloads stay excluded.

Examples of useful logical contracts are Produced(Count,Pair,Bool) and
Compared(Pair,Pair). Their constructor/match arities are respectively three and
two, not their flattened word counts. Retain existing contextual constructor
lookup, exact record/domain nominal identity, exhaustive match, stored values,
wholeassignment, forwarding and explicit helper results. Existing exact private
whole-outcome input inference can be reused; no structural/field-name guessing
or new solver is needed. Record-payload scalar pattern binding remains deferred.

Each logical field has its own snapshot. Evaluate constructor arguments once,
left to right, completing record/scalar guards before outcome publication.
Copies, parameter reassignment and extracted match bindings must not alias later
changes to the original record/outcome. A match selects one active alternative;
nonselected fields/padding must never be treated as active values or trigger
unselected guards. Err/Refused code0 and nullary alternatives remain distinct.

Compute field intervals by their checked scalar-leaf widths, not field index:
a scalar before a two-word Pair shifts the following Bool past all Pair words;
two records occupy separate complete intervals. Apply existing bounded width/
generated-slot budgets **before expanding storage**. Three logical fields do not
mean three flat words, and no arbitrary new two-record/flat-width allowance is
introduced. Existing inactive-padding initialization/copy rules remain; physical
padding is not directly established by a scalar observer. No private layout is
promoted into a native ABI.

Keep public mixed declarations/helpers deferred initially (S_UNSUPPORTED for a
closed public mixed declaration). The private gate proves the variable-width
field/copy/offset behavior before publishing that broader module contract. Public
sole-record outcomes from #342 remain unchanged. Public scalar wrappers may use
private mixed outcomes internally, keeping their existing scalar/Result/native
ABI. Core record-outcome prototypes remain excluded. Default API keeps private
record-bearing sums omitted; selected scalar APIs omit body-only contracts.
Agent context still exposes ordered logical outcome fields, record definitions
and transitive domains as finite canonical JSON, not invented host offsets.

After Root adoption, use a tiny private producer/helper/scalar-wrapper corpus.
Independent cases should weight leading/trailing scalar fields differently,
use distinct record values/flags in both positions, and cover:

- Logical constructor/match arity versus flat width; exact nominal mismatch and
  duplicate/scope refusals; a three-scalar legacy neighbor.
- Record/scalar/record-field snapshots through copies, parameter resets, joins,
  wholeassignments between different-width alternatives and empty/error0 arms.
- Ordered conversion guards, skipped alternatives, trap sentinels and the
  existing slot-limit refusal; native scalar-result ABI remains a separate gate.

Use status-sensitive scalar observations to avoid branch/output collisions and
reuse earlier values where the semantics are actually identical. Do not claim
raw inactive padding, universal call counts or native correctness from those
observations; no new raw-carrier framework is needed.

Compatibility adoption is explicit: #341 N08's private mixed-arm S_UNSUPPORTED
forecast must remain in its old CASES when the same closed Source becomes an
admission positive. #342 N07 is public mixed and remains refused in this private
slice; any later public promotion needs its own adoption record. Neither is a
new blind case, and no published historical oracle is silently rewritten.

Proposal only: no implementation, Sources or harness before Root selects. No
compiler reads/research/execution, builds, shared writes or commits; no token,
performance, representation-default or native-proof claim.
