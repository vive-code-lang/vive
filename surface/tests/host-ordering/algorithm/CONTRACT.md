# Source-owned ordering policy contract

This is an informed, unrun next-slice contract, frozen before implementation
after Astra authored the literals and Codex reviewed their original inputs.
At the freeze, no provider implementation,
Source algorithm, receiver or new language feature was supplied. The
[plan](plan.json) reuses the earlier 36 literal inputs and answers; it does not
refresh them from an implementation or claim a token-efficiency result.

Source will own the complete eligibility decision: empty order, index-prefix
length, one-segment paths, exact names, uniform relative direction, and the
final successful code 0/1/2. Six transparent Core procedures supply counts,
indexed direction bits and indexed string equality. None may call
`ordering_host`, classify eligibility, normalize/intern names or prepare a packed
representation. This is Source control logic over provider accessors; direct
Source field/index syntax and stored or returned borrowed children remain absent.

## Existing mechanism and exact boundary

The proposed signatures in `plan.json` fit the existing
[host binder](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/core_calls.py): one or two distinct retained
host roots plus ordinary word inputs, with named `Err`/`Ok` outcomes. The actual
implementation must still pass fresh Source and Core admission. No Core
compiler/runtime or Source grammar change is currently required by this route.

The provider advertises the exact public `Order`, `Condition`, `Index` and
`IndexField` schema from the earlier [Source plan](../source-plan.json).
Authority comes from a fresh complete checked projection with `hostView:true`,
not duplicate Source field declarations. Each accessor is nongeneric. All
inputs use Core `val`, remain live on both exits, and have no returned loan.
Its sole `result?:word` is vacant at entry, live only on success and absent on
error. Prototype parameter names must exactly match the Core names.

`Count` is `0..4294967295`; `Code` is `0..2`. The Source outcomes are
`CountRead { Err, Ok(Count) }`, `BitRead { Err, Ok(Bool) }`, and
`Reply { Err(Code), Ok(Code) }`, in that declaration order. An accessor refusal
maps to `Reply.Err(0)`. Invalid selected Count/Bool words cause the existing
domain trap; they are never converted into ineligibility or ordinary error.
Count increments remain representable: increment only while `i < n`, so the
last value is at most the admitted `n`.

Bounds checks belong to every indexed accessor, including when called outside
the algorithm. Missing condition, segment or index field returns `Err()` with
no fresh word. A path of length zero or two is a valid length observation.
The equality accessor compares the requested segment with the requested index
name; it does not require a one-segment path. Thus equality can be true for a
nested path while the Source algorithm still returns `Ok(0)`.

## Policy, domains and observation order

Read Order count first; zero returns `Ok(0)` before querying Index. Otherwise
read Index count and reject an insufficient prefix with `Ok(0)`. For each
position, read path length, require one segment, compare exact names, then read
Order and Index directions. Their Boolean inequality is the relative direction.
The first position establishes it; every later position must agree. Return
`Ok(1)` for matching directions and `Ok(2)` for opposite directions. The plan
fixes short-circuit order and independent refusal/domain controls.

Correspondence with [the existing Core algorithm](../../../../core/bench/defradb-ordering/host.vive)
is bounded to stable valid inputs whose **queried** counts fit Count. A queried
oversized Index length can trap even if a short prefix would suffice; a queried
oversized path length can trap where Core would return ordinary zero. There is
no full unsigned-word parity claim. An empty Order deliberately skips Index
count and its possible domain failure. These choices require review before
implementation; they are not inferred from later outputs.

Host roots and nested backing must remain live, and field-only projections must
describe the same objects throughout the complete exported invocation. Repeated
leaf calls must not observe a changing snapshot. Shared borrows and `view` do
not prove getter purity or exclude interior mutation. The intended Rust binding
uses existing fields directly; no caller repacking/cache is allowed. Getter-call
traces need not equal the monolithic Core algorithm, and repeated projections
remain visible in cost accounting.

## Independent qualification and costs

Reuse all 36 original IDs and literal codes unchanged. New accessor controls
separate missing elements from empty paths, preserve NUL/Unicode equality, and
show that adapters do not conceal ordering policy. Controlled same-signature
providers supply oversized words, invalid bits and ordinary refusal without
constructing huge containers or invalid references. They are diagnostic
fixtures, not field-only production adapters. The new misuse controls augment,
rather than replace, the existing schema/escape/target controls.

Direct Core accessors have native `Option<u64>` results; ordinary error publishes
Reference false/empty output. Source named-outcome wrappers have two public success words:
tag 0/1 plus payload, with canonical zero padding for nullary `Err()`. Their
native carrier is `Option<(u64,u64)>`; only a Source trap returns `None`.
Algorithm `Err(0)` is ordinary success with `[0,0]`, distinct from `Ok(0)` with
`[1,0]`. Freeze independent signatures for scalar-index accessor callers; the
existing host-only Rust observer cannot simply be reused unchanged for those
extra arguments. Reuse its input construction infrastructure explicitly as trusted.

Require fresh checked metadata, both Source emission styles, Reference input
values and safe Rust calls over the same original records. Hostile pointers or
impure getters are not valid refusal probes. Keep ordinary errors, domain traps,
ABI rejection and admitted wrong translations separate. No implementation or
campaign count is asserted until its receiver is reviewed.

Compare against the existing Core algorithm and qualified forwarding wrapper
with matching public outcomes and the same bounded input contract. Count the
new Core accessor bodies, Source prototypes, schema/binding/setup, complete
generated deployment and all task/repair/tool costs. Common infrastructure may
be itemized once in a matched comparison; it cannot disappear from cold-use
totals. Measure first and repeated calls separately, including repeated getter
and string-comparison work. Allocator attempts alone cannot establish no-copy;
short Source text alone cannot establish the minimum 2x whole-agent gate.

Any later authorized commit must use `type(scope): imperative summary`.

## Development implementation

The six [accessors](provider.vive) at `c642f77a8` and complete
[Source policy](source.vive) at `871d511da` pass Source checking, exact public
API checks and both requested Core emissions/admissions using tools refreshed
at `9910aa979`. The [guarded first-cohort receipt](../../../../docs/research/results/host-source-algorithm/summary.json)
at `b0d4d5617` passes all 36 original histories in each requested style:
72 Reference and 144 O0/O3 native observations, four builds, 167 actors and
699 ordered Git guards. Generated Rust is byte-identical between styles;
this is one Source implementation. The earlier unguarded development pilot
remains separate from that receipt.

The Source and generated call graphs call only the six new accessors; the
historical `ordering_host` declaration is imported but never called. An
independent read-only audit checked raw outputs, original host values/UTF-8,
API/context, exact masks and cleanup. All four executables are retired,
recovering 15,204,352 allocated bytes. Twelve synthetic/orchestration and three
retained-receipt groups pass ordinary and optimized Python. These are finite
functional observations with trusted input/allocator observers, with no
no-copy, getter-purity, lifetime, native-refinement or performance theorem.

The separate [wrapper controls](accessor-source-plan.json), frozen at
`8151c0633`, map the 16 accessor cases and full-word entry boundary to
[public callers](accessor-wrappers.vive). Whole and all six selected APIs match
the authored contracts. The [guarded indexed-wrapper receipt](../../../../docs/research/results/host-source-accessors/summary.json)
at `0cd23c789`, using actual tools `ae02a6b37`, passes all 16 literals and
the separate physical-u64/Count entry boundary. Twelve Core clients yield
34 Reference and 68 O0/O3 native observations across 24 sequential builds,
167 actors and 705 ordered Git guards. Valid zero/false, five nullary read
errors and the entry trap retain distinct public results. Two of the six
inline/shared Rust pairs are identical; these remain requested modes of the
same frontend and wrappers.

All 24 executables are retired, recovering 89,505,792 allocated bytes. Twelve
synthetic/orchestration and three actual-receipt groups pass normal/-O, alongside
nine input-only observer groups. An independent raw/literal/input/API/ABI audit
found no blocker for this scope. Source inspection places the entry guard
before the call; this is not an independent getter-call trace.

## Controlled domains and ordinary errors

The [controlled-provider packet](controlled-source-plan.json) freezes eight
domain/short-circuit and six ordinary-error substitutions. Its
[guarded receipt](../../../../docs/research/results/host-source-controlled/summary.json)
at `0813a4507` / actual tools `78f0354d7` passes 339 actors and 1,398 guards:
14 exact provider fixtures, 28 Reference and 56 native observations across
56 sequential O0/O3 builds. Every fixture changes one selected procedure body
and rebases one import; all headers and five sibling bodies remain unchanged.
These intentionally false projections test the boundary rather than certify
production adapters.

The selected count/path value `4294967296` and Boolean word `2` trap. The upper
Count bound succeeds through the direct wrapper, with no huge allocation or
policy loop. Three short-circuit cases retain `Ok(0)` before an invalid result
would be selected. Each of six nullary getter errors becomes ordinary
`Reply.Err(0)` with public `[0,0]`. These are outcome observations, not getter
traces. Independent receipt review found no blocker; all 56 binaries are retired,
recovering 209,264,640 allocated bytes. Twelve synthetic/orchestration and three
actual-receipt groups pass normal/-O.

## Asymmetric argument roles and admitted counterexamples

The [role packet](accessor-role-plan.json) adds six cases because earlier small
inputs cannot distinguish every same-kind index permutation. Its
[guarded receipt](../../../../docs/research/results/host-source-roles/summary.json)
at `733231d23` / actual tools `78f0354d7` passes 107 actors and 469 guards.
The correct cohort yields 12 Reference and 24 native observations across four
builds. Five routing permutations per requested mode separately pass Core
admission with unchanged public ABI, roots, result slot, continuations and
relative import. Ten Reference and ten O3 native observations detect their
explicit wrong predictions. Compiler refusals are not counted as detections.

Independent receipt review found no blocker. All 14 binaries are retired,
recovering 52,142,080 allocated bytes. Twelve synthetic and three actual-receipt
groups pass normal/-O. The one asymmetric ASCII input and five routing faults
per mode are bounded checks, not exhaustive miscompilation detection or new
Unicode evidence. Preserve the original cohort counts. Broader wrong-policy
controls and complete matched costs stay open.
No source/compiler syntax changed. The [component cost diagnostic](../../../RESEARCH.md#host-policy-authoring-measure-the-boundary-ceremony)
records the extra provider authoring cost before any efficiency comparison.


## Binding misuse and the direct Core boundary

The [frozen misuse packet](misuse-source-plan.json) passes its first guarded
campaign at `d45087c8b`, using actual tools built at `b24eac0b4`.
[Raw evidence and summary](../../../../docs/research/results/host-source-misuse/summary.json)
retain 42 actors and 208 Git guards. All three copied providers admit before
and after their Source checks: eight Core admissions and eight complete
snapshots include the unchanged original provider. The variants change only a
private Source formal name, a Core scalar input kind, or Core error-result arity.
Other procedure bodies, original host imports and complete schemas remain intact.

Each variant rejects `check`, selected `api` and both callable emission modes
with exact `S_LIBRARY`, exit 2 and empty stdout, under existing and absent
output/map states. All 24 refusals preserve product bytes, modes, kinds and
absence, as well as protected source/provider trees. Thirteen synthetic and
three retained-real-receipt groups pass normal/optimized Python. Independent raw
inspection found no blocker for this finite claim.

The separate original getter receives the unsigned maximum scalar index and
returns ordinary error through Reference. It has the same `false/[]`, null-fault
publication as the earlier Source Count-entry trap. Their different causes
follow from the retained direct getter and pre-call Source guards; no new getter
trace distinguishes them. This campaign adds one Reference observation and no
Source-runtime, native execution or Rust build. Executable stat observations
are stability checks, not tool authentication or a semantic theorem.

## Fair cost controls

The [comparison packet](comparison-plan.json) and [cost guide](COSTS.md) separate
Core using the same six fallible word accessors from a future direct typed-host
baseline. Charge complete providers/imports, companion wrappers and agent
context/repairs rather than treating generated Core as an authoring control.
The independent same-accessor policy is saved at `7f190c8f6`; its first
Core development check refuses a repeated scalar through a host read. A bounded
scalar-preservation footprint/proof review precedes qualification and token
accounting. No matched efficiency or performance result follows yet.
