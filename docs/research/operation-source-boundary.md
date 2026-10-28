# Operation source boundary: retain the obligations, infer the plumbing

Broader S5 research · original source/query review at `bcb62cb0`, unchanged in D47.
[S-OWNER-007](../../surface/spec/SPEC.md#s-owner-007) implements one private
incoming view/duty and consuming terminal. The later
[S-OWNER-008](../../surface/spec/SPEC.md#s-owner-008) implements complete private
operation forwarding with literal word bindings and separate owning exit roles.
Its [actual source/runtime qualification](../../surface/tests/operations/split/README.md#private-source-forwarding)
is distinct from the earlier controls below. D54 adds bounded
[private operation continuations](../../surface/tests/operations/composition/ADMISSION.md),
qualified through public tools at `54450d13`. General owning bodies, stored
products, nested operation calls and event adapters remain pending.

The next connector needs more than a shorter spelling for cancellation. It must
represent a value that cannot be discarded, a dependency on one exact live view,
and a call that returns several independent obligations. These mechanisms should
also serve file positions, transactions, borrowed iterators and other resources.
They are not an I/O-specific exception to the ownership rules.

The [operation corpus](operation-contracts.md) remains the independent behavioral
contract. The published [Core owned-read library](../../core/bench/resource/owned-read/protocol.vive)
is a useful source control, with a narrower scripted event policy. Neither its
query nor its passing native fixtures establish real device quiescence.

## Separate custody from checked behavior

Core's `ba366b9b` handoff adds [checked caller theorems](../../core/bench/resource/owned-read/ReceiptCallers.lean)
for `late_ack_stale`, `take_target_stale` and `target_first_stale`. For arbitrary
unequal generations and the recognized checked matcher/caller instructions,
these prove refusal preserves the original pending duty, exact backing contents
and capacity where present, and modeled machine memory. The receipt is consumed;
fresh success outputs remain vacant. These are conditional checked-library
behavior results, stronger than merely observing equal custody declarations.

The [witness probe](../../core/bench/resource/owned-read/ReceiptWitness.lean)
distinguishes stale-check removal from a changed success value: the former loses
the affected witness despite still typechecking; the latter keeps the stale
refusal result. Equivalent code with a different instruction shape may need a
different witness. This handoff was source-reviewed here; its proof execution
is Core's separately recorded evidence, not a fresh Surface proof run.

Keep these links beside the independent behavior receiver, rather than infer
them from a retrieved type card. Receipt origin is still trusted, and neither
the theorem nor Surface admission establishes native OS/device quiescence,
adapter authentication or general C-renderer correctness.

## What the actual checked interface says

The compiled declaration query at Core tools `1431e7cc` exposes eleven public
procedures. It omits the private ready-token and receipt issuers. The following
table records custody, excluding the shared `slot` and retained scalar operands.
An ordinary refusal is a real branch with its own complete live set.

| Call | Incoming values | Success | Refusal |
| --- | --- | --- | --- |
| `submit` | ready token, backing | submitted read | same ready token and backing |
| `cancel` | submitted read | read waiting for both receipts | same submitted read |
| `acknowledge` | both-pending read, ack receipt | target-pending read | original both-pending read |
| `target_first` | both-pending read, target receipt | backing and late-ack obligation | original both-pending read |
| `late_ack` | late-ack obligation, ack receipt | settled identity | original late-ack obligation |
| `target_alone` | submitted read, target receipt | backing and settled identity | original submitted read |
| `target_after_ack` | target-pending read, target receipt | backing and settled identity | original target-pending read |
| `recycle` | settled identity | next ready token | no ready token; identity retired |
| `close_ready` | ready token | no token | no token |
| `duplicate_ack` | target-pending read, ack receipt | same pending read | same pending read |
| `stop_observing` | target-pending read | same pending read | same pending read |

The query gives *allowed exit shapes*, not evidence that both exits are reachable.
For example, the scripted `duplicate_ack` body always refuses. Receipts are
consumed on both exits of the receipt-handling calls. A mismatch returns the
original operation; it does not return a reusable receipt. Preserve these details
instead of deriving custody from operation names or a generic success/error rule.

`Read<P>`, `Ready`, `LateAck`, `Settled` and `Receipt<K>` expose an exact
`slice<word>` dependency through `anchorView` and each formal's `loanFrom: slot`.
`Read`, `Ready`, `LateAck` and `Settled` have `resource: false` despite
carrying a permit that cannot be silently discarded. `Receipt<K>` is different:
it contains a disposable decoded event payload, not the pending duty. Its type
and anchor still matter, and receipt handlers consume it on refusal as well as
success. That flag describes the declaration form; it is **not** a disposability
or trap-cleanup certificate. The query also omits fault effects
and inferred generic disposal requirements. Final emitted Core still needs
ordinary admission.

## Five connector requirements

**Keep an exact view dependency.** An anchored value refers to the caller's
specific live `slot`, not merely an equal address/range or another view of the
same type. The dependency must survive moves, helper calls and branch joins.
Reject substitution by two same-typed descriptors, including two empty slices
from one allocation. Copying a numeric handle cannot reconstruct this fact.

**Separate obligations from finalizable owners.** The synchronous Surface owner
profile selects a terminal that consumes its owner on both
ordinary exits. Pending work has no such terminal. It must be returned, advanced
by a valid event or transferred under an explicit policy. Reject a potential
trap that would abandon it. Do not insert a cancel request and assume cleanup
completed; do not silently block until completion or add a scheduler.

**Preserve the whole branch result.** `target_first` returns two independently
useful values: reusable backing and an identity that remains unavailable.
`submit` refusal returns two original obligations. A first source profile should
support a bounded, immediately destructured linear result with named roles,
preserving formal order and exact nominal identities. This proposes a capability,
not a chosen tuple/sum spelling or general resource-container implementation.
Implicitly losing a duty, copying the packet or ignoring a live duty in a partial
match must fail. A returned backing buffer may still be explicitly finalized
through its admitted terminal; that does not settle the late-ack obligation.

**Select explicit closed phases.** The first bridge can name the finite checked
instances `Read<Submitted>`, `Read<Both>`, `Read<AfterAck>`, `Receipt<Target>` and
`Receipt<Ack>`. It need not implement general Surface polymorphism. Importing
those types must not grant private construction or access to their stored permit.
Substitution must preserve anchor and ordinary-exit metadata; today's word-only
instance substitution is insufficient.

**Keep event authority outside source syntax.** A typed receipt proves only what
the trusted issuer establishes. The first scripted adapter may mint receipts for
tests in its own module. A real adapter separately establishes origin, generation,
receipt kind and target quiescence before returning memory. Merely making an
integer look like a receipt is not an admissible conversion. The scripted fixture
mints one initial permit per slot. Its exact view establishes association; a
multiplexed provider must still distinguish requests and authenticate receipt
generations. Static anchors do not provide that event authentication.

## Build the smallest useful slice

1. Freeze source-level positive/misuse neighbors before implementing new admission.
   Begin with one exact view and a ready-token transition that either transfers
   custody or returns it. Keep the private constructor inaccessible.
2. Add one split success/refusal result, with two same-representation values in
   distinct roles. Compare both Surface call strategies with direct checked Core.
   Catch swapped roles, missing owners and incorrect restoration on refusal.
3. Add the phase transitions and both target/ack orders. Observe the intermediate
   backing and identity states from the frozen S1 histories, not just final values.
4. Add pending observation transfer and shutdown refusal as explicit policies.
   The first implementation may reject unsupported exceptional exits; it must
   never synthesize a false completion to make source type-check.
5. Only then qualify one real adapter and measure source, agent work, compiler
   costs and complete runtime roots. Keep the single-word correlation generation
   bound separate from the scripted Core fixture's full-word generation field.

No new Core instruction is assumed. A private word-only host driver may exercise
the internal connector, but it is not a public host ABI for anchored values. The
existing numeric prototype, synchronous resource modules, SSH and all other RP
contracts retain their current behavior and evidence boundaries.

The immediate authoring aim is to avoid spelling physical slot moves and cleanup
labels while leaving boundary obligations explicit. Whether it saves tokens is
an experimental question. Count all adapters and teaching, preserve failed
attempts and retain the existing compact Core controls. No source or binary-size
win follows from this design proposal.


The Core reviewer checked all eleven rows against the public D47 interface.
The local query used tools `1431e7cc`; the reviewer separately reported matching
public and lexical queries across D46/D47. These are source/interface checks,
not another execution of the event histories. That original review left paired
D47/C46 unchanged. The later D50/C49 private-terminal subset has its own frozen
[qualification](../../surface/tests/operations/retire/README.md); it does not
implement the broader split-result, cleanup or event-adapter proposal.

The first [source neighbors](../../surface/tests/operations/source/README.md) exercise
thirteen actual Core positive/misuse pairs before Surface admission changes.
They include Core-authored disposal examples and the equal-empty-view control.
This source gate is separate from S1 histories and native behavior qualification.

## Incoming validation is a custody edge

A private procedure that receives a pending duty cannot apply an ordinary
scalar entry guard and then abandon that duty on guard failure. This matters
before an operation as well as after one. A domain annotation does not authorize
an exceptional exit, even if the eventual operation would consume the duty.

The first incoming-duty proposal therefore accepts no scalar input beside its
one view and duty. Checked local literals can supply a later operation's scalar
arguments without creating an unhandled entry failure. This is a bounded
bring-up choice, not a permanent ban on values next to resources.

A richer connector needs a complete contract for each boundary:

| Boundary | What must remain accounted for |
| --- | --- |
| Input validation before a call | Every incoming duty and receipt; validation has not executed the provider |
| `target_first` success | Returned backing and a separate live late-ack duty; the input read and receipt are consumed |
| `target_first` refusal | The original read duty; the receipt is already consumed |
| Failure after success | Both returned backing and the late-ack duty, unless an admitted action has already transferred or consumed each |

Three mechanisms merit comparison: an explicit validation outcome returning all
incoming values; validation before an issuer mints or transfers the duties; or a
separately checked refined-input boundary that makes the failing edge impossible.
The first changes the result shape, the second requires a callable staging
interface, and the third requires a real refinement contract across Core calls.
None is supplied by merely assuming that an agent will pass a valid integer.

For the next split-result source fixture, keep the operation value a checked
local literal and freeze the distinct success/refusal live sets first. Its
linear success contains the returned backing and LateAck; its refusal contains
the original Read<Both>. A whole-result forwarding or immediate match must
preserve those roles. Returning the buffer never implies that the identity may
be reused. Tests must also reject a scalar failure before transfer, a failure
that drops LateAck after returning backing, and a refusal that resurrects the
consumed receipt. These are source-contract requirements, not a newly admitted
Surface outcome or a proof of external quiescence.

The next [split source corpus](../../surface/tests/operations/split/README.md)
retains that candidate and its independent physical control. It uses existing
candidate product/Result notation with closed opaque role aliases. The private
control uses Core's ordinary exits for the two owning alternatives; it does not
reuse the scalar tag/payload transport or grant a third duty-abandoning trap.
This is a source contract under evaluation, not an admitted Surface extension.

## Compare whole-contract forwarding before adding product machinery

The first useful body only forwards a checked operation with one known scalar.
Repeating its full type graph, phases and result roles in Surface may cost more
tokens than the direct Core control. Preserve the explicit product candidate,
but compare it with this unimplemented extension of existing literal forwarding:

```text
module completion;
finish = core.target_first(value:0);
```

Here the proposed provider namespace names the checked `--core-library` input.
It is not an implemented implicit import. Existing
S-MODULE-004 forwarding selects public Surface functions and does not authorize
this resource-bearing Core target. An explicit ordinary import named `core` must
keep its existing meaning and win resolution. Only an otherwise unbound `core`
qualifier can select the explicit checked provider, in the new standalone private
profile. Its module admits no imports or local type/body declarations. This
avoids stealing an existing Surface import when a Core library is also supplied.

The mechanism would derive the **complete** private callable contract from the
public declaration: exact view dependencies, nominal phases, remaining inputs,
separate output roles and both ordinary live sets. Binding `value:0` creates one
checked local word; the provider may update that local on either exit, and the
wrapper disposes of it afterward. It neither removes an owner nor converts an
owning outcome to a Boolean. The remaining contract must appear in private
authoring context, without a user-written copy that can drift from the provider.
Ordinary public `api` visibility must not publish these private owning boundaries.

Compare both spellings against the same independent Core receiver and the
strongest direct Core control. Count provider-query/context retrieval and shared
declarations consistently: a short source line alone is not an agent-token win.
Reject private targets, bound resource arguments, unknown roles, invalid literals
and any projection that erases an exit obligation. Start with retained scalar
literal bindings and complete result forwarding; arbitrary partial application,
captured views, stored closures, destructuring and host exports remain separate.

This alternative can eliminate the need for a stored product in the first slice.
The explicit product remains necessary to evaluate later selective consumption
and composition. First build a syntax-independent literal-specialization plan;
choose the source route only after its admission and API obligations are covered.
The [prospective source corpus](../../surface/tests/operations/split/forwarding-source.json)
now freezes five positive cases and sixteen refusals, including ordinary import
precedence. Bind every scalar role before entry, and keep source literals within
the existing `0..4294967295` bound. The internal Core-word plan's larger range
does not authorize a wider Surface profile.

## The next gate is composition, not a shorter alias alone

A private forwarding declaration is a useful boundary, but it does not yet let
an agent express the complete lifecycle in Surface. The next source experiment
must select and consume ordinary results inside a body while preserving the
same independent receiver. Keep this separate from OS readiness, completion
authentication and the broader async adapter.

Start with a complete `target_first` call and two explicit branches. The success
branch owns reusable backing **and** a separate late acknowledgement duty; the
refusal branch owns the original read. Both have spent the target receipt and
retain the same exact view. The source must make those branch-local roles
available without requiring a second, manually maintained copy of the provider
signature. Compare the retained named-product candidate with direct inferred
branch bindings before selecting a spelling. A source grouping may flatten to
Core slots; it cannot make an anchored duty storable or freely copyable.

Freeze these independent behavior and refusal cases before extending bodies:

| Case | Required result |
| --- | --- |
| Target refusal, then retry | The same read is returned; the spent receipt cannot be reused |
| Target success before acknowledgement | Backing can be used and released while the late duty remains live |
| Late acknowledgement refusal | The late duty survives and the identity cannot be recycled |
| Settlement and generation exhaustion | Reuse advances the identity only where allowed; exhaustion retires it |
| Early return or failing scalar work | Every live duty remains accounted for; no implicit abandonment or guessed finalizer |
| Branch join | Exact view, phase and occupancy agree, or the join rejects |
| Same-shaped second view | No substitution for the original root |

Measure a complete lifecycle client against the strongest idiomatic Core
client, with shared providers, adapters and retrieved contracts charged on both
sides. The Core review already improved the single wrapper from explicit
labels/drops to ordinary refusal propagation and, for this read-only parameter,
a direct literal. Retain those stronger controls. A provider may write a retained
word; that case still needs a private local rather than a direct literal. The
new admission holdout keeps that distinction executable.

Do not treat a source-only ratio for forwarding one operation as evidence of
whole-agent savings, useful composition, a new runtime, or application parity.
The paid authoring cohort remains stopped; this next gate begins with independent
source and runtime controls, not another model request.
