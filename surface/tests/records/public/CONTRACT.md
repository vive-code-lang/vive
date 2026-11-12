# Proposed public copyable record contracts for Source reuse

Candidate only; Root adoption is required before a harness or implementation.
The only new spelling is `pub record`. Existing positional construction,
read-only projection and whole-value copy/assignment semantics remain unchanged.

A public record exposes a closed ordered field contract. Each field is Bool,
a public numeric domain, or another public acyclic record declared in the same
module. Imported public numeric domains retain their ordinary canonical identity;
foreign record-valued fields remain deferred in this first slice. Any public
record exposing a private domain/child refuses S_VISIBILITY, including unused
exports. Private records, constructors and helpers remain private.

A Source importer may name/construct a public record and read its fields through
ordinary import aliases. Canonical type identity belongs to the defining module;
equal field names/types/layout never equate foreign record nominals. Context and
API tables preserve declaration field order and recursive public dependencies.
Public scalar APIs do not acquire record dependencies merely from private body
use; selected Source record APIs must include their closed record/domain tables.
All-public module API retrieval follows the existing public sum/export protocol.

Public Source helpers may explicitly name these copyable public records in
parameters/results. Inputs and results remain explicitly annotated; private
record-input inference does not cross this boundary. Such functions use the
existing `surface_only` API marker and S_ENTRY native export refusal, whether
the record occurs on input, output or both. Ordinary scalar wrappers retain the
existing two-word input/one-word output native contract. No public/native record
ABI, Core-record prototype, owner/outcome/loan/host/generic field or field mutation
is added. Source record invocation must not be described as native ABI support.

The small fixture will export Pair and same-module Bundle(item:Pair,bonus:Count),
with public make/copy/wrap/unwrap helpers. A scalar importing caller constructs
Pair, uses an explicit imported type, copies through public helpers, reassigns
original/enclosing values and reads projected nested snapshots. It preserves
the earlier scalar result n+(flag?1:0), including Count narrowing trap/sentinel.
Only existing #335 behavior rows are reused; there is no new numeric oracle.

Controls isolate unused public records exposing a private domain or child;
a foreign public Pair whose fields use the *same* defining public Count domain;
private helper access; and native entry refusal for public record input/output
helpers. Exact proposed codes: S_VISIBILITY for exposure/private access,
S_TYPE for foreign nominal mismatch, S_ENTRY for native record entries.

Compatibility review: the earlier private-record public-input case must remain
refused. Its original S_UNSUPPORTED forecast is historical; if public Source
contracts are admitted, naming a private Pair in a public signature should now
receive S_VISIBILITY under the ordinary privacy rule. Preserve its old CASES
and record deliberate diagnostic adoption rather than silently rewriting it.
No previously invalid private-record export should become admitted.

Same-module nested definitions stay acyclic and use existing field/source/slot
budgets. No owner, host, inference default, concurrency or representation policy
changes. No compiler implementation has been read or run; no research/build/
shared write/commit. This is a proposal, not a token/performance/native-proof win.
