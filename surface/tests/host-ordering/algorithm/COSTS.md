# Ordering cost controls

The frozen [comparison packet](comparison-plan.json) defines the executable
requirements and source accounting. This note explains the two comparisons.
The independently authored
[Core accessor control](core-accessor-control.vive) is now qualified against
all 36 original and 14 controlled literals at matching `d5955dc88` source/tools:
50 Reference and 100 O0/O3 native observations. All 30 executables are retired.
[Exact Core receipt](../../../../docs/research/results/host-core-comparison/summary.json)

The unchanged Source main also repeats its original 36 histories on those tools:
72 Reference/144 native observations across the two requested styles.
[Fresh Source receipt](../../../../docs/research/results/host-post-scalar-source/summary.json)
The fresh Source-controlled replay at `80275e67a` also passes all fourteen
histories: 28 Reference/56 native observations, 339 actors and 1,398 guards.
Its sealed journal reconstructs exactly to the validated final receipt. Earlier
cohorts keep their original source/tool pins. The Core file's frozen unrun comment
records authoring-time status and is deliberately preserved. The initial
repeated-input refusal led to the bounded scalar-preservation repair, which
admits repeated indices and literal inputs directly. The [frozen source accounting](accounting/README.md) now measures exact authored
files and component spans. It reports no whole-agent, timing, deployment-size
or acceptance result. Direct typed-host control B remains unimplemented.

## Measured source diagnosis

[Exact counts and scopes](../../../../docs/research/results/host-ordering-accounting/summary.json)
use tiktoken 0.12.0; columns below are `cl100k_base` / `o200k_base`.

| Authored component | Tokens |
| --- | ---: |
| Complete Surface policy | 529 / 538 |
| Core primary prefix, component diagnostic | 423 / 427 |
| Complete Core file, including Count companion | 530 / 534 |
| Complete Surface wrapper file, including five unused wrappers | 302 / 316 |
| Shared provider plus original host | 936 / 937 |

The Surface policy component is 25.1% / 26.0% larger. The extracted Core prefix
has not been separately qualified, so this is a component diagnostic. The
complete primary loads have almost equal totals but unequal companion scope;
the accountant emits no ratio for them. Paired two-entry actual cold totals are
Surface 1,767/1,791 versus Core 1,466/1,471, with the unused wrappers explicitly
charged. These are actual qualified files, not optimal clients. Retain all
three scopes and finite reuse scenarios rather than choose a favorable one.

The minimum 2x corpus/whole-agent gate remains unchanged and unmet by this
workload. Shared cold dependencies dominate this tiny example. Repeated outcome
initialization/matching and interface declarations are next compression targets;
independent semantic/guard/custody cases must precede syntax or lowering changes.
Independent Git-byte, tokenizer, component-boundary and exact-arithmetic review
found no count or scope blocker.

The references are Source policy `871d511da16cdbb4324d32387585447828d2b322`,
provider `c642f77a8de9e3138e9112d0a645eae759f83959`,
[behavior](../behavior.json) at `4dcb3af2d02ac2090bcb9884f1c1d957494a746a`,
the [algorithm contract](plan.json) at
`9910aa9791f86adaaf333be6a3b71f49dc1c7ea0`, and the
[controlled histories](controlled-source-plan.json) at
`d4a1f4cb11011ae44a72c6ca27b28fc623cf908f`.
Source and provider implementations informed this authored control; its
instructions are not copied from generated Core. These disclosed development
cases are not a held-out authoring study.

## A — Same six fallible word accessors

Compare the complete Source policy with `core_ordering`. Both use
exactly the six provider declarations: Order count, Index count, selected path
length, exact name equality, Order direction and Index direction. The provider
retains every host/scalar input on both ordinary exits. A getter produces one
fresh word on success and none on refusal. Neither client may delegate policy
to the imported historical `ordering_host`.

Both public policies take retained read-only `Order` then `Index` and publish
two fresh words in declaration order: `tag`, `payload`. Ordinary success and
error use the public success exit: tag 1 is `Ok`, tag 0 is `Err`. Ineligibility
is `[1,0]`; getter refusal is `[0,0]`; invalid selected domain values use the
public failure exit with no outputs. Native transport is
`Option<(u64,u64)>`, distinct from the getter's `Option<u64>`.

The selected observation order is fixed:

1. Read and guard Order count against `4294967295`; zero returns `Ok(0)`.
2. Read and guard Index count; a shorter Index returns `Ok(0)`.
3. At each position, read and guard path length, then require exactly one
   segment. Compare exact names; false returns `Ok(0)`.
4. Read and guard both direction words against 1. Require uniform relative
   direction and return `Ok(1)` or `Ok(2)`.

Every ordinary getter refusal becomes `Err(0)`. All selected count/bit guards
remain necessary at this word boundary, including with the deliberately false
diagnostic providers. An unselected invalid getter does not cause a trap.
The loop increments only when `i < n <= 4294967295`, so its next index remains
representable; `xor` of guarded direction bits remains 0 or 1.

The candidate uses five reusable word locals, common terminal outcomes and
compact fallible calls. Its `host_names_equal` call uses repeated `i` and
literal zero. Current Core permits these inputs when its checked read-only
scalar certificate applies; actual admission and Rust export must still
qualify this particular call graph. Do not copy generated argument snapshots,
temporary slots or labels into a deliberately verbose Core baseline.

`core_order_count` is a separate companion to Source `read_order_count`.
It observes `4294967295` through one getter on an empty Order, without a huge
host allocation or policy loop. Qualification must preserve all 36 original
policy answers and all 14 controlled histories, with this companion handling
the upper-bound history. Accessor-role and misuse checks retain their separate
counts. A Core rejection or Rust type error is not an admitted behavioral
counterexample.

## B — Direct typed host access

This comparison asks a different question: how the current accessor-based
Surface policy compares with idiomatic Core operating directly on the same
original host objects. Start from
[`core/bench/defradb-ordering/host.vive`](../../../../core/bench/defradb-ordering/host.vive),
with a separately reviewed variant using the same public tag/payload ABI and
queried-Count limits as Source. Do not force six getter calls or repeated
projections onto Core. Reuse borrowed slices and selected records where the
checked lifetime rules permit it.

That variant must query Order count first, skip Index count for empty Order,
and guard selected Order/Index/path lengths before using them. The existing
unmodified Core policy does not implement these exact Count guards or public
outcomes and is therefore not yet this matched control.

Direct typed `bool` fields, Boolean XOR and the branch result of `str-eq` need
no validation of an arbitrary word 2. This preserves the typed boundary when
Core and the Rust host implementation actually provide those types. It is a
stronger capability contract than the six word getters: the 14 synthetic
word-getter substitutions do not automatically apply. Any adapter receiving
an arbitrary word still needs the guard; moving it elsewhere does not remove
its cost. Current Surface host binding remains word-based, and this comparison
introduces no new admission or syntax.

Both comparisons require initialized live backing and stable field-only host
projections for the complete synchronous invocation. Shared references do not
authenticate getter meaning, prove purity or exclude interior mutation.
Unchanged-input and allocator observations are finite checks, not a universal
no-copy or lifetime theorem. Diagnostic providers intentionally violate the
production projection meaning and cannot validate it.

## Charge the actual closure

| Treatment | Task-specific authoring | Actual shared/imported source |
| --- | --- | --- |
| Surface A | Complete `source.vive`, including domains, sums and six private prototypes | Complete `provider.vive`, then original `core/bench/defradb-ordering/host.vive` |
| Core A | Independently authored policy and its import | The same complete provider and original host file |
| Core B | Reviewed direct-host policy and its imports | Its actual schema/host dependencies; do not add the six-accessor provider unless used |

The imported host file also contains historical `ordering_host`. Disclose its
actual parsing, query and retrieved-context cost even though the new clients
must not call it. Separately inspect which definitions survive into native
exports and linked products. An import is not a zero-cost policy oracle.

Report cold totals with every required declaration, provider implementation,
schema/binding discovery, host implementation, construction, validation and
repair. Common infrastructure may be itemized once **per treatment**, with an
explicit reason it is common. Reuse reports must state a finite reuse count
and show both setup and marginal costs; never silently amortize a provider
over unlimited future tasks.

The Core file also contains its qualification-only Count companion. Do not
inflate the primary-policy denominator by counting that companion only for
Core, or hide it in an all-14-history comparison. Freeze equivalent task scope
and exact component spans before counting. Prefer separate study entry files
or a paired two-entry task; retain complete-file cold totals alongside any
component diagnostic. The Source companion is in `accessor-wrappers.vive`,
which also contains five unrelated wrappers: disclose that actual closure and
apply the same task-specific/shared-component rule.

The existing Source 529/538 and provider 489/490 token figures in
[`surface/RESEARCH.md`](../../../RESEARCH.md#host-policy-authoring-measure-the-boundary-ceremony)
are unmatched component diagnostics. They exclude imported source and task
costs. Generated Core/Rust is compilation output, not the independently
authored Core baseline. Include generated text in agent costs when the model
retrieves or inspects it, and retain generated bytes for compiler/deployment
accounting without treating them as authored tokens.

## Qualification before a ratio

1. Freeze A's exact declarations, public ABI and independent original/controlled
   literal expectations. Have the Core author review avoidable verbosity;
   qualify literal/repeated scalar inputs rather than assuming admission.
   Freeze B's distinct typed/stable-host contract separately before authoring it.
2. Admit every actual source/provider/export with matching immutable tool pins.
   Check complete public schemas, closure bytes, retained inputs, ordinary
   errors, traps and refused misuse. Run Reference and safe native controls
   against the same literal corpus without deriving answers from either arm.
3. Pin target, flags, linking, toolchains and timed boundaries. Measure source
   checking/provider queries, Core admission/export and Rust compile/link CPU,
   wall time and peak RSS, with cold and incremental costs separated. Campaign
   orchestration time is not a compiler benchmark.
4. Freeze runtime shapes before timing: early/late rejection, forward/reverse,
   field counts and string lengths, using identical original objects and host
   bindings. Preserve correctness outside the clock and observable useful work.
   Report construction/validation, first calls and steady state separately.
   No packing, cached decision or prepared representation may disappear into
   one arm's setup. Follow the [benchmark policy](../../../../benchmarks/POLICY.md).
5. Compare matched release products with the same public exports, target and
   linking policy. Count required runtime/support objects and sidecars. Test
   observers and their allocator instrumentation are not deployment controls.
6. Run the separately registered whole-agent study with teaching, queries,
   outputs, failures and repairs included. Publish paired per-task/family
   results and failure-inclusive totals; this disclosed helper cannot stand
   in for held-out tasks or the aggregate minimum 2x gate.

Passing the minimum 2x gate would begin the next improvement cycle. Neither
short source, zero observed allocations nor one faster helper completes the
language, whole-agent or complete-deployment goals.
