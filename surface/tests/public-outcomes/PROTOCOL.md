# Public copyable outcome inputs

Prospective implementation contract; freeze these cases before changing the
compiler. This extends ordinary typed functions and module contracts, not the
unimplemented policy or match-expression sketches. The goal is reusable typed
libraries without exposing ad hoc flag/payload parameters. Source-token savings
and whole-agent gains must be measured separately; none is promised here.

## Admission and representation

Public Surface functions may take explicitly annotated, closed copyable Results
and named sums using the same types already allowed for private parameters.
Public module signatures close over public scalar payload domains and public
sum declarations. Preserve declared module/type identity through aliases and
diamonds; equal layouts/ranges never erase nominal distinctions. Private input
inference stays monomorphic. Public inference, nested outcomes, owner payloads,
Core-library outcome parameters, borrowing and generics remain excluded.

At a callable export, flatten parameters in declaration order. Each scalar uses
one word; each outcome uses its existing declaration-order tag plus the maximum
payload width. A wholly nullary sum uses just its tag. Results have tag zero for
Ok, one for Err, and one selected payload. Named sums retain zero to three scalar
payloads. Transport is the existing Core named-word ABI; no Core primitive or
runtime outcome object is added.

Before running the function body, validate every exported input, including unused
ones: tag in range, each active payload in its exact scalar domain (Bool 0/1),
and every inactive padding word zero. Invalid input traps and publishes no
output. Zero is a legitimate error payload. Narrowing and arithmetic in the body
retain their existing traps. Source calls pass checked values by independent
snapshot; input rebinding cannot change the caller or an earlier copy. Preserve
left-to-right argument evaluation and the existing scalar export behavior.

The first implementation uses `emit-core-export` for outcome-bearing boundaries.
Standalone `run`, `build` and `emit-core` continue accepting scalar-only entries;
an outcome input must receive a deliberate S_UNSUPPORTED diagnostic, never an
internal crash or accidental scalar coercion. This is an explicit development
profile limit, not a production CLI design decision.

## Closed APIs and tools

Parameter contracts use the existing API type vocabulary: scalar/named types as
names, Result as its structured two-payload contract. Include parameter-only
sums and payload domains in complete and selected APIs. Exclude unrelated private
or imported definitions. Scalar-only API bytes/fingerprints remain unchanged;
changing an outcome's alternative order changes its fingerprint and ABI.

Module calls and static forwarding may carry unbound copyable outcome arguments;
forwarding still binds only scalar literals. Reject a literal binding to an
outcome parameter. No owner or runtime partial application is implied. Context
retrieval must include the actual public signature and required type closure;
body-only edits preserve APIs while changing source revisions, and stale edits
still refuse without modifying source files.

## Independent acceptance

Literal cases cover every declared tag, zero/nonzero/boundary values, invalid
tags, each active payload's invalid boundary, nonzero inactive padding, nullary
alternatives, Bool, unused arguments, multiple outcome arguments in order,
copy/replacement, module calls and a forwarding declaration. The table fixes
physical arities and outputs before the emitter can select them. Reuse the
dimension-only native observer; it contains no language-behavior expectations
and verifies all output sentinels survive a trap.

Run the real CLI → Core admission → Reference and Clang/GCC O0/O2/ASan+UBSan,
with inline/shared calls. Refuse visibility and nominal mismatches, missing
annotations, unsupported owner/nested/Core inputs and outcome literal bindings.
Add admitted negative controls for a removed tag guard, omitted padding check
and swapped same-typed arguments or payloads. Preserve historical rejection
records; enumerate the specifically promoted public-input sources separately
instead of rewriting old qualification evidence.

Review Surface S-OUTCOME-005 and S-MODULE-002/004, Core VC-003 and the shared
compatibility manifest before publishing the capability. Shared spec files are
currently with Core Organization; obtain their handoff before editing them.
The existing word-call/export machinery is sufficient in principle, but only
actual integration establishes the connector for this slice.
