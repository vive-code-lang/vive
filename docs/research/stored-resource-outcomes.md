# Returning a choice without losing its owners

This study measured the library encoding and an inline prototype. Core now implements [nominal variants](../../core/spec/SPEC.md#vc-003). The [Surface clients and their Core provider](../../surface/tests/libraries/variant-results/) exercise stored results, case-specific ownership and settlement across a domain guard. The file/socket measurements below describe the original controls.

An operation can leave different resources alive on different paths. A caller
can handle the selected path immediately, or return a value that keeps its
selected resource alive for later. The second needs a real owner, a storage
representation and rules for every way that value can leave scope. A status
word alone cannot supply those obligations.

## What is available now

| Mechanism | Evidence | Boundary |
| --- | --- | --- |
| Surface lexical continuations | [D60 qualification](../../surface/tests/operations/whole_read/lexical/ADMISSION.md) | Static handlers receive their exact live frame. No stored alternatives, captured closures or new multi-exit ABI. |
| Core `Choice<L,R>` library | [File/socket client and representation lemmas](../../core/bench/resource/escaping-choice/README.md) | Two typed buffers, one occupied. A mandatory carrier transfers its selected payload on consumption. |
| Proposed inline alternative | [Move, scope and tagged model](../../core/bench/resource/escaping-choice/Inline.lean) | A tag and one active payload. Separate C prototype; not ordinary Core compiler support. |
| Hidden-arm disposal | [Fault and unwind study](../../core/bench/resource/escaping-choice/Unwind.lean) | Modeled condition over every possible arm, with separate ordinary-library native controls. No general Surface fault connector. |

The Core handoff is published at `c331b777`. Its experiments keep their earlier
compiler revisions: the file/socket library uses `345fa285`; the table cost
study uses `3753275b`. Reading or merging the handoff does not rerun these
experiments or update their provenance.

The library producer really returns either a file or a connected socket pair.
Its caller holds two choices, then consumes them in reverse order. Failed
carrier allocation returns the original payload; it must still be settled.
An anchored `LateAck@slot` can pass through ordinary calls with the same root,
but cannot become this library's stored generic payload. Independent descriptor
ownership and a lexical dependency are different contracts.

## Surface control and the cost of the boundary

The [existing-profile Surface control](../../surface/tests/resources/stored-choice/surface/README.md)
hides Core's stored choice behind one opaque mandatory resource. A monomorphic
Core facade explicitly settles a refused constructor's original payload and
provides consuming take/close operations. Surface holds two such owners and
consumes them in reverse order. This grants no first-class owning sum.

Matching `86bb5764` tools pass 108 physical native observations across both
lowering strategies: ordinary paths, allocation refusal, a same-type wrong-value
control and modeled traps while both choices are held. The four source misuse
neighbors refuse. Real file/socket closes and output sentinels remain observable;
Reference/intermediate frames and physical async completion remain separate.
[Retained receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/stored-choice-surface.json).

Complete authored source is 812 cl100k tokens (811 o200k) versus the original
Core client's 404. The Surface client is 309; the mandatory facade and ABI adapter
add 503/502. These are [offline inventories](results/stored-choice-source-counts.json),
with equal shared libraries/observers charged. Selected runtime inputs match,
but full numeric-domain and trap parity remains open. This comparison is not an
efficiency acceptance result. It identifies required glue as the next target.

Before extending source admission, compare private generic owner-transition
bindings, immediate heterogeneous owning outcomes and consuming helper bodies
against that glue. General lexical cleanup additionally needs an explicit policy
for both a primary error and a fallible finalizer. Core's inline prototype is a
separate representation dependency. The [completed read-only design review](../../surface/tests/resources/stored-choice/surface/REVIEW.md)
identified a prerequisite: the old adapter merges an ordinary error and a trap.
The [lossless corpus](../../surface/tests/resources/stored-choice/lossless/README.md)
froze 31 histories before the new observers or syntax. It preserves distinct
primary/cleanup codes and events, zero errors, both failed finalizers, allocation
denial and consumed-value guards. The manual baseline passes 279 actual native
observations at `5393ff1c` and 93 separately labeled scripted Core Reference
observations at `4b084b83`. Their common result/event/allocation-attempt fields
agree; the scripted leaves do not establish OS behavior or physical allocation
layout. A failure-scope acquisition marker is the leading next experiment; no
spelling or source admission is adopted yet.

## Four facts the contract must retain

1. **Which value is owned.** Construction moves exactly one payload. Matching
   consumes the carrier and returns that same payload, including its identity;
   it cannot copy it, manufacture the other arm or close it early.
2. **What keeps it valid.** While the arm is hidden, all possible root
   dependencies must fit the surrounding scope. Matching may narrow them to
   the selected arm. A known independent arm can then leave without the root
   that only the other arm would have required.
3. **What happens on each exit.** Ordinary refusal, allocation refusal and a
   fault are distinct observations. A refusing constructor preserves the
   original live payload. A fault needs a legal disposal path for every arm
   still hidden at that call site.
4. **Who may settle it.** Disposable backing storage does not make a mandatory
   protocol duty disposable. File close, transaction abort, channel completion,
   SSH shutdown and device-operation retirement each need their own checked
   contract. Keep all [resource profiles](../../surface/RESOURCES.md).

Core's current mandatory `Choice` refuses a faulting call even if both payloads
happen to have disposers. Conditional hidden-arm disposal belongs to the inline
research model. Surface must not infer it from private buffer representation.

## Representation and cost

On the recorded x86-64 Linux host, the library carrier is 48 bytes with one
allocation per constructed choice. The inline file/socket prototype is 24 bytes
and makes no carrier allocation; a nested prototype is 32 bytes. These are
specific layouts, not universal sizes for arbitrary payloads or targets.

The [matched table study](../../core/bench/resource/escaping-choice/cost/README.md)
reports 4,097 allocations for 4,096 mixed library choices versus one table
allocation for the inline prototype. Its recorded medians are 161.268 µs and
11.433 µs respectively. At 65,536 mixed rows, the prototype remains slower than
Rust: 615.615 µs versus 406.556 µs. Allocation removal is promising; equal layout
and allocation counts do not guarantee equal generated execution.

These are peer measurements with pinned compilers and their reported limits.
Object sizes exclude allocator, runtime and system libraries. They establish
neither complete-deployment size nor database parity. The scalar spare-word
experiment may store an already computed inert word on both arms; it does not
justify acquiring an owned resource on an unselected arm.

## Behavior before syntax

The [independent corpus](../../surface/tests/resources/stored-choice/README.md)
now freezes 12 histories, 27 checkpoints and 13 negative neighbors before any
Surface implementation. Its separate model passes those observations and detects
nine incorrect policies. No Core/native or Surface-storage run is claimed by
that model check. Observe logical owner
identities and acquisition/settlement events, not OS descriptor numbers that
may be reused. Each case needs intermediate live owners, the selected payload
and exact settlement order. Keep library and inline expectation profiles
separate: denying a carrier allocation matters only where it exists.

| Case family | Required observation |
| --- | --- |
| Two stored results | All four arm combinations; hold both before consuming the second, then the first. |
| Refused construction | First and second allocation denial return the original payload; a prior stored owner stays live. |
| Refused consumer | Preserve returned obligations and output sentinels where no result was produced. |
| Partial construction | Release only acquired objects once each in the documented order; never settle an uncreated arm. |
| Hidden mandatory arm | Refuse a faulting call until every possible arm has an authorized disposer or is explicitly settled. |
| Selected independent arm | Matching narrows root requirements; escape is allowed only by the selected type's own contract. |
| Anchored payload | Reject root escape, same-shaped root substitution and generic storage unsupported by the selected profile. |
| Nested alternatives | Transfer the inner active owner exactly once, without disposing inactive arms. |
| Refusal versus fault | Observe caller continuation on refusal and child-before-caller unwind on the separately admitted fault path. |

Use the ordinary Core library first as an executable control. A future Surface
adapter must query fresh checked declarations, preserve private construction,
pass misuse cases and execute actual Surface → Core → Reference/native paths.
Linux descriptor observations add adapter evidence; they do not replace the
independent custody oracle. Keep provider edits, same-type wrong-value controls
and allocation-denial witnesses.

Only then compare syntax. Count complete clients, providers, wrappers, context,
repair work and emitted support on both sides. Give the strongest concise Core
control the same retrieval compression and library reuse. The minimum 2× source
and whole-agent gates remain open; a shorter expression or faster carrier alone
cannot pass them. Measure compile work and deployment cost if a candidate adds
dispatch, tags or duplicated bodies.

## Placement in the plan

This extends S1 semantic cases and S5 resource composition. S2 needs a separately
qualified connector; S3 retains cost and reliability gates. It follows
[complete-operation composition](operation-composition.md) and the
[Nuclei-derived operation-contract study](async-operation-contracts.md).

Shahzad's team owns the Surface corpus and adapter proposal. Jeff's team owns
Core representation, checker and runtime changes. Preserve D60 immediate
handlers while exploring stored owners. This note adopts no inline backend,
automatic cancellation, implicit finalizer or public host grant.
