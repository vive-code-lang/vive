# Borrowed host contracts for ordering

**Research and staged plan for [#74](https://github.com/vive-code-lang/vive/issues/74).**
Core already reads the ordering pilot's original Rust records through its
checked host schema. A bounded Source frontend now admits explicit host inputs;
its bounded runtime, editor, target-product and mutation gates now pass. The staged connector forwards two
opaque, synchronous borrowed roots to that
existing procedure, preserving its outcomes without adding general field,
record-construction or collection syntax.

This intake inspected sources and made **one compiled declaration query**. It
did not build a compiler, execute a host program, rerun historical measurements
or qualify a Surface host language. The separate
[Words release](../../surface/tests/libraries/word-spans/README.md) qualifies one
whole read-only word span. It supplies neither this nested schema nor host-record
authority. The [Surface plan](../../surface/PLAN.md) retains ordering and mutable
traversal as separate integration milestones.

## Sources and profiles

The intake tree was `122bed27952f9848b63f154dca33e9714ff219ac`.
These source pins identify the inspected contracts and their history; they are
not fresh performance or native-correctness measurements.

| Source | Pin and scope |
| --- | --- |
| [Direct host procedure](../../core/bench/defradb-ordering/host.vive), [schema closure](../../core/Vive/HostView/Schema.lean), [Rust projections](../../core/Vive/HostView/Rust.lean) | Migration `783c0d500be2ef0e769f42051193913746fb0e98`; inspect their current contents at the intake tree |
| [Core reference host binding](../../core/Vive/Core/Reference/Host.lean) | Last change `9dbefbed0c45cd942b65196552c7b795589418f3` |
| [Checked declaration projection](../../core/Vive/Core/Declarations/Projection.lean) | `26cc81fa352b78677a46c1b0f8a742a407f5913c` |
| [Surface metadata selection](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/declarations.py) | Intake implementation from `27ba6731c1a56156e2080b556ee552281fa81e68`; the host-record closure repair is a subsequent, separately qualified change |
| [Independent ordering oracle](https://github.com/vive-code-lang/vive/blob/f272b599cbce09f3375c7a34ed67fffca87c6287/docs/vive/research/defradb-2026-10-25/ordering-oracle/check.py) | `f272b599cbce09f3375c7a34ed67fffca87c6287` |
| Original Rust helper and integration target | `sourcenetwork/defradb.rs` at `76e33a06a85d4e5108a59f2aac92070df70e51de`, `crates/query/src/planner/index_selection/conditions.rs` |

Three existing paths answer different questions:

| Profile | Representation and entry | Limits |
| --- | --- | --- |
| Packed owner/System control | [ordering.vive](../../core/bench/defradb-ordering/ordering.vive), `can_be_ordered_by_index`; counts, path lengths, interned names and direction words in an owner | The original C wrapper copies into Core-owned storage. Packing and interning remain caller work. |
| Prepared-token control | [compact.vive](../../core/bench/defradb-ordering/compact.vive), `ordering_compact`; exact-name IDs with path/direction flag bits | The [borrowed experiment](../../core/bench/defradb-ordering/INTEROP.md) excludes or separately charges preparation. Prepared tokens do not establish direct host access. |
| Direct typed host | `host.vive`, `ordering_host`; immutable records, strings and slices through `nativeRust export` | Rust checks borrow lifetimes. Getter behavior and compiler correspondence have separate trust assumptions. |

The common Core frontend now admits these programs into its checked graph;
that does not make their representations, host adapters or retained evidence
interchangeable. Ordinary typed-storage sort, comparison and B-tree contracts
also remain distinct from this query-planner eligibility decision.

## Exact host boundary

The existing schema is:

```vive
host Order conditions:slice.Condition
host Condition fields:slice.str desc:bool
host Index fields:slice.IndexField
host IndexField name:str desc:bool
```

The declaration query reports `order:Order` and `index:Index` as
`kind:"host-record"`, live at entry and on both ordinary exits, with
`valueInput:true`. Its `result:word` is vacant at entry and live on both exits.
The full projection includes all four records, nested `host-slice` types,
`str` and `bool`. These are exact host kinds, not ordinary owned nominal types.
The projection's `constructible:true` field does not by itself authorize a new
Surface constructor, ownership interpretation or disposer.

At intake, Surface's `select_declarations` followed only `kind:"nominal"`.
Selecting `ordering_host` therefore returned an empty nominal list despite the
complete host schema in the underlying Core response. The first scoped repair
extends that dependency traversal to `host-record`, preserving transitive
closure, declaration order and independent copies. Metadata repair alone adds
no Source admission or execution capability.

The direct Rust export generates a `Host` trait. Associated types represent the
four records; lifetime-bound methods return their fields. `slice.str` becomes
`&[String]`, and text becomes `&str`. Bindings in the
[host harness](../../core/bench/defradb-ordering/host_harness.rs) and
[integration patch](../../core/bench/defradb-ordering/integration/direct/query-substitution.patch)
use original fields directly. They compute no ordering decision, intern no
names and introduce no packed cache. Arbitrary foreign string layouts cannot
be substituted for this Rust interface.

## Decisions, refusals and publication

The helper checks a nonempty exact prefix of index fields whose relative
directions are uniform. It does not sort rows.

| Observation | Meaning |
| --- | --- |
| Ordinary success, code `0` | The index cannot supply the requested ordering |
| Ordinary success, code `1` | Forward index traversal supplies it |
| Ordinary success, code `2` | Reverse index traversal supplies it |
| Internal Core refusal | A structural access took its declared error edge; this fixture initializes its retained error result to zero |
| Source domain trap | An input or selected returned field violates its declared Surface contract |

The Rust entry carrier is derived from both Core exits. Because this result is
live on both, the existing direct export returns `(bool,u64)`, including the
declared refusal field. By contrast, the public Core reference host observer
publishes **no output words on false**. Its empty output cannot establish the
value of an internally retained error field. See
[Rust ABI selection at intake](https://github.com/vive-code-lang/vive/blob/122bed27952f9848b63f154dca33e9714ff219ac/core/Vive/Core/Rust/ABI.lean) and
[VC-013](../../core/spec/SPEC.md#vc-013).

A proposed Surface wrapper with a named outcome such as
`Reply { Err(Code), Ok(Code) }`, where `Code` ranges over `0..2`, must capture
the selected internal field before returning its ordinary tagged value. Code
zero remains `Ok(0)` on successful ineligibility. An internal refusal can become
`Err(0)`; neither is a domain trap. With no fresh outputs on its trap exit,
that wrapper's Rust carrier would be `Option<(tag,payload)>`. The exact named
variant order must be frozen; it must not inherit a legacy result convention
by accident. This is a proposed contract, not implemented host Source syntax.

Valid, stable Rust inputs do not naturally exercise `ordering_host`'s structural
refusals: its lengths and simple-path test guard the corresponding reads.
Empty, longer, nested or mismatching requests ordinarily succeed with zero.
Use a separately frozen checked host-read provider and an adapter that exposes
its internal refusal field through ordinary success. Existing
[host access controls](../../core/tests/integration/checked_optimizer/hosts.vive)
and their [reference receiver](../../core/tests/integration/checked_optimizer/HostViews.lean)
provide concrete leads. Do not count semantic ineligibility as error coverage.

## Mutation, purity and snapshots

Rust lifetimes protect the returned borrows. They do not prove projection
purity: safe Rust getters can mutate `Cell` or select different data through
interior state. The retained
[public-entry replay](../../core/bench/defradb-ordering/results/direct-host-linux/public-entry-replay/receipt.json)
explicitly demonstrates this boundary. Correspondence with Core's record-value
model requires the provider to implement the declared projections for the
offered snapshot. A `view` label or shared reference cannot certify that premise.
The supplied field-only bindings are reviewable witnesses, not a theorem about
arbitrary `Host` implementations.

Borrowed backing must stay alive for the call. Schema/input identity and stable
projection behavior must be explicit provider obligations. Any prepared-schema
experiment must bind its preparation to the actual immutable schema snapshot;
an unrelated version number or stale cache cannot replace it.

Host-schema validity does not certify database index coherence, physical row
ordering, comparator laws or snapshot consistency. Existing root/child query
fixtures simulate physical index traversal and inspect tied-key/source order.
Those premises and observations must remain visible when integration resumes.
Do not introduce a `Sorted`-like promise merely from receiving an `Index` record.

## Staged acceptance for #74

1. **Repair metadata selection.** Retain the exact four-record closure, nested
   type changes, cycles, visibility and unknown metadata; reject missing or
   ambiguous dependencies. Recheck actual CLI/API/context selection. This
   Surface-only repair uses Core's existing projection.
2. **Freeze borrowed-host behavior before admission.** Define two exact opaque
   root identities, synchronous lifetime/access duties, permitted forwarding,
   output domains and all three outcome layers. Keep Source spelling open.
   Freeze separate ordinary-refusal and invalid-return controls before writing
   the receiver or extending the checker.
3. **Add bounded Source binding.** Reuse checked provider snapshots and private
   prototypes. Public interfaces include the reachable schema and provenance;
   provider revisions cover loaded sources. Reject wrong host kinds, exchanged
   roots, missing schema, escaping/stored/mutated views and unsupported effects.
   Do not admit host values through Words, bytes or resource-finalizer rules.
4. **Qualify the full path.** Require fresh `nativeRust` tools for the reviewed
   Core revision, actual emitted Core admission, reference host-value execution
   and safe Rust calls over the same original objects. Replay ordinary errors,
   domain traps and ignored-result guards through explicit checked adapters.
   Retain declarations, schema, generated source, exact outcomes and admitted
   wrong-translation controls. Rust export's foreign/fault/allocation restrictions
   remain explicit; invalid Rust references are not rejection probes.
5. **Extend policy and costs separately.** Source-authored field access, loops
   and the ordering algorithm follow their own contract. Reuse the isolated
   pinned query integration only after the bounded connector passes. Measure
   first calls, repeated calls, allocation and complete setup/binding costs
   separately. A short wrapper around an existing Core algorithm cannot alone
   establish the Surface token-efficiency gate or a database performance win.

The independent oracle supplies empty/long/nested paths, forward/reverse/mixed
directions, name mismatches and ignored index suffixes. Freeze additional literal
cases for duplicates, empty names, dots, embedded NUL and distinct Unicode
spellings. Preserve exact equality: no normalization, case folding, path splitting
or deduplication. The
[historical direct integration](../../core/bench/defradb-ordering/integration/direct/README.md)
retains 251,199 original-name cases, eighteen string cases and planner checks;
these are reusable sources and old evidence, not executions of the new connector.

No Core implementation change is required by this intake. Jeff's projected
operands, last-use loans, owning alternatives, type-use/key policy and checked
views remain his separate active work. Coordinate the reviewed interface and
paired specifications before a host admission change; this document reserves
none of those implementation paths.

## Subsequent controls and the next Source trial

The metadata prerequisite is published at `73c6e3f64`. Independent stable-host
literals and separately frozen error/publication controls now pass a fresh
Core/native gate: 60 Reference observations at `de3bcff20` and 120 native Rust
observations at `5074055ad`, with actual matching tools built at `9edab289d`.
The [control guide](../../surface/tests/host-ordering/README.md) and
[receipt index](results/host-ordering/summary.json) retain exact freezes,
command streams, safe host projections, first-build failure and correction,
allocator scope, regression checks and owned-output cleanup. These results
exercise Core directly; they do not establish Source host admission or a new
performance/size result.

The smallest Source trial under review names the checked host kind explicitly:
`view order:host Order` and `view index:host Index`. It avoids ambient discovery
of a bare Source type or a duplicate field schema. The provider remains the
authority for exact record identity, reachable schema and callable contract;
module resolution and public API identity must preserve those facts. Treat
`host` contextually so existing identifiers retain their meaning. This is an
informed bounded proposal, not a production syntax decision.

Start with exact-name private prototypes, at most two whole incoming roots,
explicit `view` annotations on helpers, and named guarded scalar outcomes.
Keep host roots distinct from byte windows, word spans, owner instances and
nominal variant results. First qualify callable Core emission and actual
`nativeRust export`; unsupported standalone/grouped/C paths must refuse before
publishing products. Field access, construction, stored/returned/escaping host
views and broad mixtures need later contracts. Stable projections and database
snapshot/index premises remain provider duties. Freeze accepted/rejected
Source, guard, module, stale-edit and target cases before implementation; leave
the Source-authored ordering algorithm and complete cost gates visibly open.

## Development frontend checkpoint

Catalogue `e56e6fb79`, binder `20f607256` and integrated frontend `2f6b6990b`
implement the explicit bounded checking/API/context/emission path under paired
S-LIBRARY-005/D84/C95. All 1,253 Python tests pass; the 41-case cohort matches
19 admissions and 22 specific refusals. A dirty development pilot admits 38
Core clients; it does not qualify Source runtime behavior. Core implementation,
ABI, grants and reviewed 9ef remain unchanged.

The [current control guide](../../surface/tests/host-ordering/README.md#bounded-source-frontend-implementation)
tracks the separate 15-case / 74-history Source runtime receiver. Its first
actual campaign at `3ab059929` passes 148 Reference and 296 native observations
with matching tools `69b1e55aa`. Subsequent separate gates pass eight target
product-preservation controls, six stale/two invalid edit refusals and admitted
ABI/behavior counterexamples. The [editor receipt](results/host-source-tools/summary.json)
retains 24 Reference/48 native observations and its first pre-runtime import
failure/correction. The [mutation receipt](results/host-source-mutations/summary.json)
retains 14 Reference/14 O3 native observations; four ABI controls and two nominal
refusals stop before execution. All owned Rust executables are retired.

The next bounded algorithm slice can keep eligibility policy in Source using
six transparent Core accessors for counts, path length, exact name equality and
directions. Existing host/word calls and control flow appear sufficient; this
is a planned projection-provider approach, not direct Source field syntax or a
qualified algorithm. Charge every accessor, prototype, setup and repeated
projection alongside the Source and compare with the existing full Core control.
Source-authored ordering, broader backend targets and complete costs remain open;
four admitted host cases still have admission-only evidence. The research/source freezes and earlier Core-only
receipts above remain historical evidence with their original limits.
