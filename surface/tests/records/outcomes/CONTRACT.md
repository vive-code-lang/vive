# Proposal: copyable records inside private outcomes

Recommend one bounded first slice: **private `Result[Record,Code]` success
payloads**, and private named sums with nullary/scalar alternatives or one
record as an alternative's sole payload. Code remains an existing numeric domain
or Bool. Records may contain existing acyclic nested records, but their leaves
remain numeric/Bool. Do not add outcomes inside records, nested outcomes,
record-valued errors, owners/loans/host values, generics or recursive payloads.
Private helper input/result contracts remain explicit in this first gate.

This supports a useful parse/build/validate pipeline returning a checked product
or an exact error without splitting its fields into parallel scalar functions.
No new syntax is needed. Constructors retain existing contextual resolution:
`Ok(Pair(...))` under declared `Result[Pair,Code]`, or `Have(Pair(...))` under a
named outcome. Missing/ambiguous nominal context must not guess a type or select
a same-shaped record. Existing constructor/function-name collision rules remain.

The outcome and active record payload are copyable snapshots. Construct, store,
copy, wholeassign, return and pass an explicitly typed private outcome parameter.
Changing the original record, outcome local or helper parameter cannot change an
earlier copy. Ordinary exhaustive match binds the selected record as a snapshot;
its fields then use existing projections or irrefutable record bindings. Reading
inactive payloads or silently converting foreign record nominals is invalid.

`?` may extract the record success snapshot and propagate the exact scalar error
contract into the containing Result. Its error domain must match nominally, as
before; Err(0) propagates as an error rather than success/absence. A containing
function can compute a different success type from that record while preserving
the same Code. Ordinary match/forwarding and Result locals retain current rules.
Existing scalar pattern-bind syntax may remain **excluded** for record payloads
until separately qualified; no new refutable pattern or implicit `else` is needed.

Evaluate only the chosen constructor/arm, preserving argument/field guard order.
A record-construction/helper trap publishes no partial payload or caller result.
Discarding/copying an outcome must not erase a required guard. Existing bounds
apply to recursive width and copies before expanded storage is allocated. Keep
Source semantics independent from any chosen internal tag/payload flattening.

**Boundary:** initially publish only existing scalar wrappers. Private record-
bearing outcomes have no native entry transport. Existing scalar Result two-word
and named scalar-outcome ABI/tag/padding rules remain unchanged and keep their
old controls. Public Source record-bearing outcome contracts, if selected in a
later small gate, require closed public record/domain visibility, `surface_only`
and native S_ENTRY in either direction; they must not inherit legacy scalar
host transport merely because their outer type is Result/a named sum. Private
records/outcomes remain private. Core prototypes/host adapters are unchanged.

Agent context closes outcome→record→field/domain dependencies, in field/variant
declaration order and canonical nominal names, and remains finite/JSON-safe.
Selected scalar APIs must not leak body-only record contracts. No inference,
public ABI or runtime default changes are implied by this private composition.

After Root adoption, freeze small independent controls for:

- Ok(record), Err(0), named record/scalar/nullary arms; contextual constructors,
  stored copies/wholeassignment, private helper snapshots and forwarding.
- Exhaustive match and record-success `?`, exact error mismatch refusal, and
  wrong-record nominal/payload/arity refusals; record-payload scalar pattern
  binding stays explicitly refused unless separately selected.
- Original/payload/parameter mutation isolation and conversion traps, with
  unchanged scalar wrapper sentinels; reuse earlier Pair/nested values where
  appropriate, without treating old histories as new independent measurements.
- Unchanged native scalar-outcome fixtures, native record-bearing-entry refusal,
  private visibility and transitive context; no call-count claim from pure values.

Proposal only: no Sources/harness before Root chooses this contract. No compiler
implementation read/research/execution, builds, shared writes or commits; no new
generic framework or token/performance/native-proof claim.
