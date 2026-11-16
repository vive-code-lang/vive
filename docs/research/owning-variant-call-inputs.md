# Consuming owners and multi-arm result bindings

Source review at `7b5ad55b2`; no executable admission or native result. This is
not admission evidence, a frozen runtime packet or an OS uncertainty experiment.

**Direct `flush(take Dirty)` returning three distinct owning arms is not admitted
by the current Surface binding.** Core can represent the resource-bearing
variant; the missing fact is transporting a consumed Source owner into that
variant-producing call with exact exit custody and trap cleanup.

## Exact entry points

* `surface/compiler/core_calls.py:169`, `CoreLibrary.variant_call`: one vacant
  nominal variant result, live on success only; every incoming formal must be a
  retained `word`. A live Dirty resource fails that input test. The provider must
  match every Core/Source arm and exact resource payload nominal. This is the
  current binder (there is no separate `bind_variant` method here).
* `checking.py:178` registers such Core-backed variant providers before ordinary
  outcome validation. At `:199`, non-provider owning sums must have exactly
  Ok/Err and one resource in each arm. Merely writing a three-arm Source sum
  therefore cannot bypass the binder restriction.
* `core_calls.py:366`, `bind_transition`: one input owner, one distinct vacant
  returned owner slot. Success transfers to the output; error owns either the
  original input or that same output nominal. It cannot return a third nominal
  on another physical outcome. The two Core exits are not three application
  states; selecting states with scalar words does not create missing owners.
* `owned_results.py:describe` and `owned_result_checking.py:signatures` admit a
  Source owning-product Ok and scalar/Bool Err. They do not add arbitrary
  resource-bearing alternatives, two owner-bearing Result payloads or a
  three-way consumer. No owning-record wrapper should be invented to evade this.
* `resources/stored-choice/surface/{README,provider}.vive` hides its choice inside
  one opaque HeldChoice. Source never inspects its arms. Lossless adds precise
  scalar outcomes/traps and cleanup observations, not a consuming three-way
  Source owner binder. These historical controls are not evidence for that API.
* `libraries/variant-results/provider.vive` demonstrates an actual sealed Core
  variant with a resource-bearing arm and scalar-only factory inputs.
  `resources/commit-ticket/{program,provider}.vive` demonstrates uncertainty
  under one ticket nominal, optional observation and consuming release that
  cannot undo an external effect. It is not a three-nominal write transition.

## Existing-feature route with a deliberately coarser boundary

A scalar-only checked Core **factory** can acquire, queue and attempt the first
write internally, then return a sealed variant with three owning arms. That
shape satisfies `variant_call` rather than `bind_transition`. Candidate logical
Source API, not claimed checked:

```vive
resource Clean using close_clean;
resource Dirty using discard_dirty;
resource Uncertain using release_unknown;
sum WriteState { Done(Clean), Pending(Dirty,Code), Unknown(Uncertain,Code) }
make_and_flush(a:Byte,b:Byte) -> WriteState;
sum Retry { Ok(Clean), Err(Dirty,Code) }
retry_known(take pending:Dirty) -> Retry;
sum Resolved { Ok(Clean), Err(Uncertain,Code) }
resolve(take pending:Uncertain) -> Resolved;
close_clean(take owner:Clean) -> Result[DoneValue,Code];
discard_dirty(take owner:Dirty) -> Result[DoneValue,Code];
release_unknown(take owner:Uncertain) -> Result[DoneValue,Code];
```

The checked factory returns an actual typed Core variant carrying exactly one
actual resource. No owner is represented as a scalar, and Uncertain has no write
or retry operation. `resolve` is an optional authoritative completion receipt:
success transfers the existing identity to Clean; refusal retains Uncertain.
It must never re-submit bytes to discover whether an earlier write happened.
Release consumes local tracking/descriptor custody on either ordinary exit and
does not write, imply rollback, erase an observed effect or certify completion.
There is no right to pass Uncertain to retry_known just because representations
share a handle word. Selected-arm cleanup still needs actual Source/Core review.

This factory route moves acquisition/queue/first-flush policy into authored Core
facade source. It does **not** compose the original Source-owned Dirty into a
three-way result, and its full source/glue cost must be charged. A real factory
acquisition failure needs its own declared Failed(Code) arm or prior checked
construction protocol; it cannot masquerade as Unknown with a nonexistent owner.
The following finite feasibility scenarios assume successful acquisition/queue.
If preserving original Source lifecycle boundaries is the goal, choose the
explicit consuming-variant binder extension instead; do not claim it already
exists. That extension must review the input owner's success/error occupancy,
selected variant ownership, ordinary Core refusal/trap cleanup and nominal roles.

## Six manually reasoned prospective histories

All use bytes `[17,33]`, logical W17 and actual observer sink initially empty.
These are semantic oracles only, not selected ABI/event spellings. Outcomes are
an explicit proposed all-cause parent policy; no numerical wire is selected.

| History | Scripted first result / actual observer progress | Parent settlement | Literal final sink / public policy |
| --- | --- | --- | --- |
| Done | Done(Clean); actual write `[17,33]` | close consumes Clean | `[17,33]`; Done |
| Known suffix | Pending(Dirty,7); actual prefix `[17]`, queue `[33]` | explicit retry writes only `[33]`, then close | `[17,33]`; Retried(7) |
| Unknown0, no progress | Unknown(Uncertain,0); observer sees no write | release only, consumes Uncertain | `[]`; Unknown(0) |
| Unknown0, complete progress | Unknown(Uncertain,0); observer sees write `[17,33]` but no receipt | release only, consumes Uncertain | `[17,33]`; **same Unknown(0)** |
| Unknown0, partial progress / release error | Unknown(Uncertain,0); observer sees `[17]`, no trustworthy progress receipt | release reports Err7 after consuming; no write | `[17]`; Both(0,7) |
| Resolution confirms complete | Unknown(Uncertain,0); observer sees `[17,33]` | resolve confirms completion, transfers same W17 to Clean without writing; close consumes | `[17,33]`; Resolved(0), preserving original uncertainty cause |

Uncertain progress is deliberately scripted/withheld by a controlled adapter;
these are not OS errno measurements or claims that a kernel returned ambiguous
counts. The native observer may know more than the application contract. All
Unknown arms forbid blind replay; settlement/release adds zero writes and cannot
restore an empty sink. Known-suffix retry adds only the suffix. Err0 remains an
ordinary application payload, distinct from trap/no publication. Native event,
byte and terminal counters need independent future observation; Core custody or
equal public Unknown0 values do not establish those facts. No durability,
asynchronous recovery, global exactly-once or new Core permission is proposed.

## Access settlement versus progress uncertainty

A first controlled adapter must withhold only the application receipt after its
synchronous provider has stopped accessing caller storage. This distinguishes
uncertainty about an already-performed effect from uncertainty about live access.
Local release does not establish a real async operation's completion or quiescence.
An async extension needs those grants and settlement facts explicitly, following
[the operation-contract research](async-operation-contracts.md). No unknown
write result may silently authorize freeing storage that an operation can still
access.

The completed [Fable review and Root dispositions](fable-direction-review.md)
select generalizing the consuming-input variant binder as the next bounded
implementation experiment. The scalar factory remains a control; no new
admission follows from selecting this direction. Track this
under Surface S5 / #78 and preserve the existing compiler/spec compatibility
process before granting new admission.
