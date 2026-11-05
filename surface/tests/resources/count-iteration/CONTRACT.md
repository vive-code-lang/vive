# R1: count iteration and synchronous owner custody

**Preregistered proposal, before implementation.** Source admission, provider
admission, Reference and native execution remain unrun for this packet. Literal
answers were authored independently of a candidate implementation. The Git
commit introducing this packet is its freeze; corrections require a separate
record without overwriting the original sources or answers.

This extends the existing [count statement](../../count-iteration/CONTRACT.md)
and synchronous retained-owner connector. It adds no Core operation, resource
runtime, automatic successful finalization, ABI or range-check optimization.
The wider [resource plan](../../../RESOURCES.md), including SSH, remains
required; a Reader fixture qualifies only its named synchronous contract.

## Admission boundary

The initial composition admits one standalone Surface module with at most one
ordinary private, nongeneric, unanchored resource nominal and a checked explicit
consuming terminal. Zero live owners is valid; one owner may be live. The public
entry has existing scalar or copyable-outcome contracts. Every body is checked,
including unused helpers and constant-zero loop bodies.

An owning caller matches acquisition explicitly outside active loops. A private
`edit` helper retains its exact input owner on either ordinary outcome. Both may
contain count loops. Eligibility follows declaration identities, roles and
checked provider shapes, never the spelling Reader. Existing non-count resource
programs retain their wider, separately qualified profiles.

The complete parsed graph is inspected before projection expansion or special
operation dispatch. Preserve this diagnostic precedence:

1. Require the normal checked Source profile.
2. A `using` failure-scope marker anywhere rejects with `S_SCOPE`; R2 stays closed.
3. Pending/no-terminal/view and private operation-unit families reject with
   `S_OPERATION`.
4. An owner graph with a read-only host or builtin Bytes/Words rejects with
   `S_VIEW`. Ordinary nominal domains with those names keep their identity.
5. Imported owner graphs, multiple resource nominals, public owner boundaries,
   owning stored sums/transitions and resource-role explicit CoreTarget instances
   reject with `S_RESOURCE` in this first profile. Ordinary private acquisition
   `Result[Owner,Code]` prototypes are required, not owning stored sums.
6. Otherwise run ordinary numeric, name, Binding and exact-custody checks.

Resource-role explicit CoreTarget instances are deliberately deferred, even if
one selects an ordinary Reader representation. Existing scalar-only explicit
targets are not forbidden by that choice. Parsed projection placeholders cannot
prove absence of a host role; retain a post-expansion role check or explicitly
exclude that currently host-only form before dispatch. Provider forwarding must
remain distinct from ordinary imported Surface forwarding, including an actual
import alias named `core`.

The selected provider must still establish its ordinary opaque nominal,
visibility, unanchored representation and acquire/edit/take occupancy. A Source
finalizer name or exit mask alone is insufficient, including for an unused
resource declaration. Native foreign authorization belongs to its actual
declaring Core module and is a separate gate.

## Custody through a count loop

Keep the S-ITER-001 AST, ordinary deferred nominal inference, immutable Binding
identity, once-evaluated guarded endpoint, fresh captured bound and dedicated
continue latch. Do not desugar the statement into an ordinary mutable while
counter or infer storage validity/purity from an index comparison.

Let the loop entry custody be an **ordered tuple of Binding identities**.
Endpoint evaluation must preserve that exact tuple on its continuing path.
Retained edit calls may change contents or read position; custody preservation
does not mean purity. A hidden consuming endpoint is refused.

Fallthrough, the backedge, `break`, `continue` and the condition-false exit retain
the exact entry tuple. `continue` advances once; break and return bypass the
latch. Nested control targets the nearest loop. The zero-trip path keeps entry
custody even when every body path consumes and returns.

A terminal function return instead obeys the function's exit contract. An
owning caller may consume and return from its body, provided its separate zero
path still settles its owner. A retained edit helper may not consume then return,
even in an unreachable or known-zero body. Ordinary propagation must not abandon
an owning caller's live duty.

Acquisition is excluded inside an active R1 loop, including transitive acquiring
helpers when the live tuple is empty. An empty tuple is an active loop marker;
it is different from no enclosing loop. While conditions are active repeated
loop contexts. A top-level count endpoint is a once-evaluated preheader before
that loop; it inherits only its enclosing loop context. An inner count endpoint
therefore remains inside its outer loop. The separately preregistered acquirer
cohort checks this distinction and release of a completed sibling loop's context.
Existing live-owner/acquiring-helper restrictions remain in force.

## Outcomes and cleanup

Preserve legitimate ordinary `Err(0)` and both primary/cleanup error payloads.
A modeled bound/body/provider-payload trap reaches the existing selected
cleanup handler. A retained helper propagates that trap to its owning caller;
it does not acquire finalization authority over its input.

A consuming terminal removes custody on both ordinary exits before selected
payload guards. A malformed ordinary terminal payload may then trap, but must
not close the consumed owner again. Existing modeled trap cleanup discards its
own ordinary cleanup payload and jumps outward. B13 and B16 deliberately check
these different policies. Neither policy promises cleanup after Core Fault,
process termination, cancellation, OS faults or a foreign unwind.

## Independent corpus and observation

The base packet has **69 distinct intended histories**, before multiplication
by candidate/control, call strategy or target:

| Cohort | Histories | Distinction |
| --- | ---: | --- |
| Legacy Reader | 20 | Exact old while Reports/events; separately authored zero-based count source |
| Observable bound | 16 | Direct endpoint read, capture, zero trips, continue, break, return, errors and malformed payloads |
| Endpoint arithmetic | 6 | Failure after acquisition but before body entry |
| Owning zero exit | 6 | Consuming return versus zero-trip cleanup responsibility |
| Nested control | 13 | For/while, while/For and For/For inner targets |
| Payload holdouts | 3 | Malformed open/body success/body error payloads, additive to the bound cohort |
| M1 migration | 5 | Safe unused-resource admission, normal input guards, no provider events |

The 36 refusal sources separate genuine custody failures, count semantics and
bounded profile exclusions. Each embedded file must equal its physical source.
Additional acquirer and representation cohorts are frozen separately; they do
not replace any base answer. [Provenance](PROVENANCE.json) records different
historical Source/provider/observer revisions honestly.

The original scalar-only count packet and all 35 original negative rows stay
immutable. M1 is its byte-identical `resource-composition` Source. With a valid
provider, the new bounded profile intentionally admits it without requiring
gratuitous acquisition. Its independently authored full/selected API contracts,
input guard failures, zero event trace and no remaining owner are separate
obligations. Do not retain an artificial rejection merely to keep an old test green.

Native qualification uses actual files and exact physical handle identity.
Scripted Reference uses its separately labeled read-position model and cannot
certify physical liveness. New observer fields must be recorded from real
provider activity; never populate them from expected rows. Check every public
word and preserve caller sentinels on traps. Public event equality alone cannot
identify every first guard: also retain product/map/guard-order controls.

Before changing admission, check the exact old while controls, complete provider
closures and manual API/setup prerequisites, retaining any first failure.
After implementation, require actual Source → checked Core → Reference/native
observations for both call styles, O0/O2 and a fatal sanitizer profile where
admitted. Missing grants, crashes, timeouts or omitted stages are failures.
Retire owned outputs after their last consumers while preserving raw evidence.

R2 failure scopes, broader resource families/SSH, imported owners, owning
variants, pending operations, async/concurrency, span mixtures, native refinement
and the minimum 2× complete-source/whole-agent gate remain separate work.
