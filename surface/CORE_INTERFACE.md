# Surface-to-Core interface

## Boundary and entry paths

Surface owns source-level syntax, name resolution, semantic domains, high-level visibility, inference, diagnostics and translation. Core owns the checked procedure/control-flow language, resource transitions, host admission, runtime and native lowering. Do not bypass Core checking by generating unchecked native code or constructing admission evidence outside its intended API.

A standalone Surface module, a package definition and a structured body in a Core frame share the [Surface expression and statement syntax](../core/Vive/Surface/Syntax.lean), [elaborator](../core/Vive/Surface/Elaboration.lean) and [procedure lowerer](../core/Vive/Surface/Body.lean). The standalone frontend resolves the module's imports. A package resolves its logical interface and the implementation chosen for each member. A framed body obtains its input and output places from the surrounding Core declaration. In each case the lowerer produces located Core declarations. `emit-core` and `emit-core-export` render them for external use. [Standalone loading](../core/Vive/Surface/Program.lean) · [Package definitions](../core/Vive/Surface/Package/Sources.lean) · [Framed bodies](../core/Vive/Surface/Framed.lean)

Lean clients can pass parsed modules to `Vive.Compiler.check`, or a single source string to `Vive.Compiler.fromSource`. File clients use `Vive.Compiler.load`. Each entry resolves names and returns the same checked procedure graph. Surface retains responsibility for its own domain, visibility and source-location rules.

`Vive.Compiler.checkExecutable` admits the selected `main` as a closed service or a scalar entry. A library export selects its root and checks the public argument and exit declarations. The selected root, its reachable helpers and their source locations remain in the checked graph.

`lake exe nativeC bind-rust FILE OUT_DIR PROCEDURE SYMBOL` writes a checked C worker and its borrowing Rust interface. The same module may contain host projections, scalar helpers and storage procedures. Surface can use only capabilities it lowers and its host adapter can supply.

For runnable Surface commands, use the [build and export guide](BUILDING.md). Core tool commands are documented separately in [Core native tools](../core/tools/native.md).

The [package driver](../core/design/packages.md#mix-surface-and-core-procedures) admits ordinary calls in both directions. A shared declaration keeps the same logical name and native worker identity when its implementation moves between Surface and Core. The [design and UTF-8 control](../docs/research/surface-core-interop.md) explain how this relates to named exports and provider bindings.

Use a [physical frame procedure](spec/SPEC.md#physical-frame-procedures) to preserve a hand-authored Core frame, including generic place types or values live only on failure. Declaring it in a `frame module` gives Surface callers the same named slots and continuations. Keeping the existing Core header and writing `surface frame {` changes the implementation language alone.

## Profile reviews and historical qualifications

For a new connector, start with the boundary and entry paths, then consult the relevant profile and its qualification. The sections below retain narrower historical reviews; their pins apply only to the stated cohorts.

The [local one-owner wrapper](tests/records/owned-wrappers/source-candidate/README.md) lowers construction and destructive unpack to existing Core resource operations. [Private consuming helpers](tests/records/owned-wrappers/take-helpers/STATUS.md) transfer the duty after argument evaluation. Traps before and after unpack settle the wrapper and the extracted child, respectively. Public wrapper transport remains open.

Pure copyable native inputs now have a separate [qualified profile](tests/records/native-outcome-inputs/README.md). Checked cleanup scopes also admit [copied field results](tests/records/field-scopes/README.md) from a complete RHS outcome. Neither grants owning fields, loans or general host/view composition.

Surface emits Core procedures with named slots, explicit call outcomes and the grants required by each operation. Core checks the linked module once. Its reference executor, optimizer and native lowering consume the same procedure graph. The [paired specifications](../docs/spec/README.md) and [reviewed sources](../docs/spec/sources.lock.json) identify the supported language and host boundaries.

The [paired reference and source review](../docs/spec/README.md) record the current
edition and reviewed Git paths. Original D90/C101 review at `a932be806` remains
historical. A separate
[count-loop replay](tests/count-iteration/README.md) at Source `9c49a7393` /
actual Core `0e10d74fa` checks its bounded scalar/host bridge under the recorded
Rust compiler envelope. Borrowed Core variant payloads and generic buffer-copy
operations add no automatic Surface borrowed-payload connector. Newer optimizer
snapshots/readmission are useful backend tools; they do not validate Surface
numeric domains, immutable indices or revision-checked source edits.

S-ITER-002 composes count loops with up to four ordinary synchronous Source owners
only in standalone implicit one-family graphs; explicit-instance/imported opaque
count profiles retain one. The separate [counted packet](tests/resources/count-four/README.md)
passes 24 Reference/48 native observations at `330b8ab8a` with runner/supervisor0;
a separate route mutation is detected by exact events. Lowering uses
existing Core calls/slots/branches and selected finalizers. Exact continuing
custody, terminal function returns and zero-trip cleanup remain distinct. There
is no new Core instruction or ABI. The
[original R1 runtime qualification](../docs/research/results/surface-count-resource/runtime-summary.json)
and [bounded R2 count/failure-scope qualification](../docs/research/results/surface-count-scopes/runtime-summary.json)
retain independent expectations and exact producing/backend pins. The latter
passes 156 Reference/468 native observations, physical owner identity and exact
declaring-module grants; its normal-tool/edited-client gates have separate
[receipts](../docs/research/results/surface-count-scopes/tools-summary.json).
These finite checks do not establish broader resource or native-refinement claims.

The bounded standalone marked-loop qualification used Core C82 and tools built from `a9a2756d`. The [qualification guide](tests/resources/failure-scope/loops/admission/README.md) retains those source and tool revisions. The broader Surface syntax remains a candidate.

The preceding C81 reconciliation remains historical. The shared-call review at
`50d8b1fc` is preserved in `896e924d`; later review `b093fda7` and composition
`820a9dc8` add bounded native call hints and optional library/media source. Local reconciliation retains 66 legacy word/byte clients and
356 terminal-fixture admissions, 268 declaration snapshots and 56 exact C
exports. These are compatibility rechecks, not new executions of old runtime or
size records. The actual public bundle independently repeats 86 Reference /
258 native observations and sixteen CLI refusals under the rebuilt C81 tools.
Fresh broad conformance passes 221 fixtures, 23 oracle inputs, 46 native storage
programs and four Rust-host inputs.

C81 permits an ordinary Core call's `-> joined` shorthand for two successors
with the same label. Each edge still has its own checked custody/borrow state;
staged writebacks remain success-only. Surface must preserve error distinctions
and validity guards before using it. It does not license merging different
resource states or treating a shared label as a success indication.

Earlier profile-specific interface review includes merge `1185614`, reverse
packed-byte maps from `31769c3` and the separately scoped `08ad40e` JoinPlan study. The ordinary admission baseline, public Rust-host export, scoped traversal and typed storage/view/reference follow-ups are described in the paired specification. This guide records interface source/record review. The conformance report separately records selected checker/interpreter/native fixtures; neither freezes the API or extends a model theorem. Core/interop work remains active; confirm the revision and current claims before implementing a dependency. See [Core design](../core/DESIGN.md), [recovered handoff](../docs/vive/20-vive-2-design.md), [source examples](../core/examples/README.md) and the [decision ledger](DECISIONS.md).

## Host scalar preservation review

D85/C96 reviews `f22aa58bc`: immutable host field/get/text-equality operations
can participate in the existing scalar-input call-graph certificate. Their
footprint contains only the declared destination on both ordinary edges. The
reference proof preserves complete scalar value and occupancy; actual non-val
writeback stays excluded, while edits to a private val copy are separate.
The [focused controls](../core/bench/scalar-inputs/host-reads/README.md) were
frozen before this bounded repair. The first focused 18-history Reference
qualification and existing scalar native C regressions pass; separate safe
Rust ordering qualification remains pending. Source grammar, value snapshots, payload guards,
public host schemas and ABI remain compatible; no direct Surface field syntax
or host purity/lifetime/native theorem follows.

## Checked direct host scalar fields

S-LIBRARY-006 now uses existing Core `field` reads from explicit incoming host
roots. Word reads require immediate named-domain guards; Bool reads use typed
temporaries and existing conversion/clearing. Fresh complete nominal schemas
remain authoritative. The [finite field gate](tests/host-fields/README.md)
separates static Reference values and safe/raw by-value native outputs from
dynamic callback traces. Getter purity, stable values and physical load counts
are not inferred. This Source extension changes no Core code/ABI/review lock.

S-LIBRARY-007 composes these reads through checked exact host-record locals,
reverse-cleared before numeric guards. Root-to-leaf callbacks are evaluated at
each authored occurrence, without cached children or stable-getter assumptions.
The [nested gate](tests/host-fields/paths/README.md) separates actual acyclic
Reference/native objects from Source-only recursive authority/depth controls.
No Core code/ABI/review-lock change or child-value escape grant is required.

S-LIBRARY-008 adds existing host-slice length/get operations with a bounded
indexed scalar path. Receiver-prefix cleanup covers index-expression traps and
get refusal; successful handles clear before guards. Contextual literal positions
reuse the Bytes u64 operand policy without new Source value types. The
[slice gate](tests/host-fields/slices/README.md) records disclosed accessor/Source
trap normalization and actual safe/raw original-object execution. Existing Core
instructions/ABI/source lock remain unchanged; indexed children do not escape.

S-LIBRARY-009 uses existing host text `str-eq` for direct equality/inequality
only. Left handles remain live through right evaluation; failure clears the
combined prefix and success clears before Bool publication. Exact UTF-8/no
normalization and unequal-false vs trap are distinct. The
[text gate](tests/host-fields/text/README.md) retains the two-root/two-word by-value
f4 marshal review and the separate JSON transport issue. No public Text type,
parser/Core/ABI/source-lock change or getter purity/cache promise is introduced.

S-LIBRARY-010 retains selected exact record/slice fields in a leading function
prefix, using typed Core locals and LIFO clear. Its internal capture kind is not
incomingHostType and cannot gain public/call/escape authority. Caller captures
survive callee normal return; modeled traps settle callee then caller. The
[capture gate](tests/host-fields/captures/README.md) separates actual dynamic Core/
native capture behavior from accessor stable-value-only controls. Core/ABI/source
lock remain unchanged; lexical/get/text capture expansion is not implied.

## Development connector

See [Build and export Surface programs](BUILDING.md) for the runnable workflow. This section defines the checked interface.

Surface emits ordinary Core procedures for standalone programs and callable exports. A standalone `main` binds its input during emission. A callable root receives word arguments at runtime and names its result slots. Both preserve explicit range guards and scalar traps and use the same Core admission, reference execution and native lowering. The [profile limits](spec/SPEC.md#implemented-scalar-development-profile) define the admitted Surface operations. The [integration report](../docs/spec/results/surface-scalar.json) records their independent outcomes.

### Direct runtime scalar export

`surface/vive emit-core-export FILE --entry NAME --output GENERATED.vive` emits a Core `surface_export` procedure with direct word formals and a vacant result. Use `nativeC export GENERATED.vive surface_export vive_NAME` to emit its C function. No input values are supplied during generation, and no automatic build command or Rust wrapper is generated.

`--export-name NAME` optionally selects the public Core procedure in both call
strategies. Explicitly named shared helpers are private to that emitted file;
ordinary Core imports can compose the modules. Names are ASCII identifiers and
cannot shadow a public supplied-provider procedure. The original unnamed bytes,
maps and source API stay unchanged. Pass the chosen name as `PROCEDURE` to
`nativeC export`; the C wrapper symbol remains a separate host choice. See
[S-EXPORT-001](spec/SPEC.md#s-export-001) and the [qualification](tests/named-exports/README.md).


The C signature contains one `uint64_t` argument per Surface parameter, followed by `uint64_t *result`. True writes a result satisfying the declared scalar contract. False means a scalar trap and leaves the result untouched; Bool false instead returns true with result zero. The result pointer must be valid, aligned and writable. The caller supplies the result slot directly. Formal words remain live on both exits; initialized scalar scratch is dropped, and a trap also drops the internal result.

The generated pure-word entry needs the runtime headers but no `runtime.c` linkage. This boundary does not admit resources, borrowed memory or foreign operations. `python3 surface/tests/cross_layer/exports.py --core PATH --artifacts OUT --cc COMPILER` exercises independent expected results and zero-argument success/trap cases through the Core reference executor and a Rust caller with runtime inputs; missing required tools fail rather than skip a stage. It records source/Core paths and Git HEAD only when the detected repository root is the expected project root. Optional `--core-revision REV` is recorded as supplied, not authenticated.

For an admitted `Result[A,B]` return, `emit-core-export` instead declares two vacant word outputs in tag/payload order. C true publishes `0,payload` for `Ok` or `1,payload` for `Err`; false leaves both caller outputs untouched. Both result pointers must be distinct, valid, aligned and writable. Direct `return helper(args);` forwards an identical nominal Result contract through inlining or existing checked calls with two outputs. Exhaustive `match` on calls or Result locals selects an ordinary tag and binds its scalar payload in the arm's scope; an argument/helper trap bypasses both arms. Scalar-returning clients can inline this operation in the standalone Core entry. This uses existing Core multi-result admission and `Vive.Core.runHostObserved`; it does not change Core or the scalar-only ABI. The [result replays](tests/results/README.md) exercise both lowering strategies and native compilers. Copyable scalar-payload Result locals use independent tag/payload slots. Binding, copying, same-contract assignment and returning locals preserve both words; match arm bindings snapshot the selected payload. Named scalar outcomes have their separate bounded transport. Exact-error scalar Result postfix `?` is implemented using ordinary branches and the containing function continuation; its error contract must match exactly. Resolved private copyable Result/named-outcome parameters lower to independent word snapshots; exact private inference only supplies those same contracts before emission, and shared calls flatten tags/payloads in argument order and reuse existing Core admission. Explicit public copyable outcome inputs use that same flattening, with entry guards for tags, active payload domains and zero inactive padding before the body, including unused parameters; see [S-OUTCOME-006](spec/SPEC.md#s-outcome-006). Core-library outcome inputs, nested/general resource payloads and general matching remain pending. The opaque-owner connector below adds its narrowly scoped cleanup path.

These existing commands are run from `core/`, using its pinned Lean 4.19.0 toolchain:

```sh
lake build
lake env lean Audit.lean
lake exe vive check examples/chain.vive
lake exe vive check-exe examples/chain.vive
lake exe vive run examples/chain.vive
lake exe nativeC examples/chain.vive > /tmp/vive-chain.c
clang -std=c11 -O2 -pthread -Iruntime /tmp/vive-chain.c runtime/runtime.c -o /tmp/vive-chain
/tmp/vive-chain
```

Surface gives a standalone scalar entry one vacant result slot and declares compiler temporaries in `locals`. Callable numeric inputs use `val`, and additive exits name the new results. The Surface runner requests `--observe` when it needs a row trace.

For generated standalone programs, substitute the generated Core file. `check` validates procedures; `check-exe` also validates the executable boundary. Keep library procedures with input owners separate from closed executable entries.

Core infers instruction/label contexts from procedure signatures. At the reviewed revision, `main` starts with vacant slots and only supported fresh grants, and both exits discharge the corresponding obligations. Emit every required error edge and preserve ownership across calls, branches and fork/join. Unsupported lowering must produce a Surface diagnostic rather than drop an operation or invent a host capability.

The ordinary scalar transport uses unsigned 64-bit words. It is a physical Core contract, not a decision that every Surface value is an unsigned word. Signed arithmetic, exact integers, floating values, records, spans and foreign layouts need an explicit supported lowering or an agreed Core extension.

## Callable C exports

The ordering pilot supplies an implemented library boundary and an independent corpus:

```sh
lake exe vive check bench/defradb-ordering/ordering.vive
lake exe nativeC export bench/defradb-ordering/ordering.vive can_be_ordered_by_index vive_ordering > /tmp/vive-ordering.c
clang -O3 -std=c11 -fPIC -shared -pthread -Iruntime /tmp/vive-ordering.c runtime/runtime.c -o /tmp/libvive-ordering.so
```

This is the Linux C-emission path. Target availability and ABI details require their own checks. The native CLI loads the checked graph and selects the library root through `Vive.Compiler.exporter`. The exported signature defines its host arguments and outcomes. A closed `main` has its own executable-entry requirements.

The implemented pilot accepts a host-owned word buffer, copies it into Core-owned storage, releases the copy and returns a status plus result. Its checked behavior does not imply zero-copy or zero-cost interoperability. Read the [callable ABI](../core/tools/native.md#calling-a-core-procedure-from-c-or-rust) and [pilot evidence](../core/bench/defradb-ordering/README.md).

Jeff's interop work targets original Rust host data without caller-visible repacking/cache rewrites, with enforced borrow/lifetime/mutation contracts and first-call costs included. Borrowed views and structured Rust rendering are separate experiments. Their implementation and measurements must be checked at their exact revisions; prepared-input controls do not meet the complete target by themselves. Surface must coordinate before overlapping that work.

## Rust callers of native Core

The ordering port reads Rust records, slices and strings through the host schema declared in its Core source. It passes ordinary checked values through calls and uses the shared bounds decisions. The binding generates a trait for the host’s call-scoped projections and lends their results to the native worker. [Direct host experiment](../core/bench/defradb-ordering/INTEROP.md#direct-rust-host-data)

```sh
lake exe nativeC bind-rust bench/defradb-ordering/host.vive /tmp/vive-ordering ordering_host vive_ordering
```

Core admission and Rust lifetime checking cover different obligations. Host implementations supply the declared field values and keep the borrowed objects alive for the call. A general preservation theorem for arbitrary host providers remains open.

The [retained actual-query integration](../core/bench/defradb-ordering/integration/direct/README.md) records the original-name corpus, string edge cases and query tests, plus a counting-allocator probe with zero Rust `GlobalAlloc` attempts in its sampled calls. That is useful evidence, not a universal allocation proof or a pinned performance win. Independent review and exact-revision validation remain required before making this a stable Surface target.

## Other recovered/current integration slices

`Vive.ScopedTraversal` admits mutable traversal plans; its model connects chunk splits and indexed single-cell write loans to the memory model. Completed traversals preserve original logical indices and exact visitation under stated conditions. The Rust adapter adds scoped execution, serial thresholds and spawn-refusal recovery, with separate host/panic/compiler boundaries. The ordinary `.vive` parser does not yet produce this traversal. Surface should map a high-level slice operation and callback contract into the admitted Plan rather than invent unchecked pointer splitting. See the [recovered traversal section](../docs/vive/20-vive-2-design.md#implemented-scoped-slice-traversal) and [K-means integration](../core/bench/defradb-slices/README.md).

The [private byte callback bridge](tests/libraries/scoped-traversal-bridge/README.md)
combines that renderer with an admitted Surface visitor through its native
pointer export. Its tape records the original index at the host, retained
writes and callback outcomes through ordinary and refused launches. The
host completes every visit. The tape does not independently observe which
index the checked visitor receives. A direct Surface Plan call and its
early-error policy remain open under [#75](https://github.com/vive-code-lang/vive/issues/75).

The [owned-record vector slice](../core/std/owned-vector.md) uses typed storage with nominal records/resources, finite generic specialization, deques/maps/sets and scoped read references. A failed push returns the original item. The separate typed C export admits live read-only word spans and call-scoped byte views, but no `ref<T>` values. A word span borrows initialized words through a const pointer and element count, with checked alignment, representable extent and conflicting aliases; it does not copy or retain the input. Stable key sorting admits an independent nondisposable payload, while the full-key heap retains its own disposal requirements. Core also admits literal word tables, unaligned packed-byte reads and writes, packed-byte maps with 24-bit layouts, in-place maps with an optional captured word, and checked two-result word division. Typed `sext` and `sar` interpret explicit 8/16/32/64-bit signed values and return full words; they do not choose Surface numeric defaults. Typed C exports publish one or more named word results only on success, in formal declaration order; all result words are disjoint from each other and nonempty byte views. The reference host API exposes the named outputs, while the word-only CLI remains a single-result path. These do not add general Surface collection or mutable-view syntax. The separate S-LIBRARY-003 connector admits one explicit synchronous read-only byte input and call-local windows; word spans use the separate S-LIBRARY-004 development connector. Collection
references and returned loans remain outside both connectors. Custom destructors, escaping/mutable references and common concurrent-resource mixing remain unsupported. These source/runtime results do not prove checker or C-renderer refinement. Preserve their limits when planning compositional Surface values.

Typed storage also supports private, synchronous, word-only foreign leaves. Native export requires an explicit host grant for each declaring module; importing the module or accepting its declaration does not grant execution authority. The origin theorem covers membership in the host-supplied grant list, while source provenance, ABI behavior, output initialization and no unwinding remain host/provider duties. The [cursor adapter](../core/std/resource.md#synchronous-foreign-adapters) illustrates resource custody across ordinary success and error outcomes. It does not implement a Surface foreign connector.

The [feature ledger](FEATURES.md) records these guarantees alongside session/network progress, task observations, cancellation/quiescence and other resource contracts. An interface extension must preserve the corresponding SF acceptance cases.

## What Surface must preserve

| Contract | Required Surface behavior |
| --- | --- |
| Value meaning | No silent signed/unsigned reinterpretation, changed overflow or precision, or implicit codec layout |
| Ownership and loans | Preserve transfer/return paths, initialization and escape restrictions; discharge required obligations on both exits |
| Errors | Keep recoverable error results distinct from traps and malformed foreign representations |
| Frame visibility | Resolve public interfaces and private storage correctly; direct raw IR cannot substitute for Surface visibility checking |
| Host admission | Validate capabilities, entry widths and the exact exported/closed entry; retain the checked certificate relationship |
| Reproducibility | Record reviewed Git and compiler/toolchain/Core revisions, flags and generated Core artifacts |
| Diagnostics | Map Core failures back to the originating Surface spans and semantic operations |

## Proof and target boundaries

Core's Lean proofs concern its modeled semantics and libraries. Surface parsing, name resolution, inference and lowering need their own correctness evidence. C rendering, the C compiler, OS adapters, foreign callers and hardware retain separate trust boundaries.

`proofs/lean/` is an independent Lean 4.35.0 formal-model project. Its idealized unbounded two-stack result and Core's counter-machine results do not establish Turing completeness for the current fixed-width numeric frontend or prove an end-to-end Surface compiler. Preserve each toolchain and theorem scope.

The root numeric frontend currently has native and bare-Wasm kernels. That does not establish Wasm support for the systems Core or a future Surface implementation. Keep per-target capabilities and runtimes explicit.

## Integration handoff checklist

Before implementation, record the exact Core commit and the source/API path being used. Coordinate any new operations, representations, loans, error or host contracts with its owner. For each milestone, retain generated Core input, positive and rejection cases, reference/native comparisons, and the important unverified boundaries. Publishing this guide does not reserve or modify Core files.

The maintained [Core C0 reference](../core/spec/SPEC.md), [Surface S0 candidate](spec/SPEC.md) and [paired maintenance guide](../docs/spec/README.md) are the current rule/compatibility references. The source lock records the reviewed interface files; fixture conformance does not implement Surface lowering.

Core's typed-storage Range fallback may pass a proved-unchanged live word by value to its private checked helper. The shared write footprint and `WordInputs.reference_slot` cover exact slot value and occupancy through ordinary instructions and both call returns. Public exports, the specialized range body and Surface source conventions retain their existing interfaces; this optimization adds no Surface connector or native-renderer proof.

Typed nominal equality includes every ordered type argument through nested records, buffers, slots and references. `Ty.beq_iff` proves the comparison exact; `checkCallArgs_named` uses the resolver's slot-list correspondence to prove the full declared type and exactly one occurrence of that actual slot. The pending-read `ReadJob` phases demonstrate this existing admission rule with phantom arguments. Family-wide disposal and provider behavior retain their existing limits.

The Core frontend rejects duplicate explicit live-field layouts within one frame, including reordered or unused state declarations. `Frame.checkLayouts_ok_iff` covers exactly that declaration check. Implicit full/empty layouts, a single explicit alias and raw cleanup remain structural; this rule supplies neither nominal custody nor terminal-action enforcement. A Surface resource connector must preserve its own phase and instance obligations through the selected admitted Core mechanism.

Typed `owner.grow` and `slots.reserve` reuse the checked reserve effect. They preserve old words or occupied sparse indices, initialize added words to zero or slots to vacant, and retain the old storage on refusal. Active read loans reject the operation before runtime. The reference array-extension lemmas and native relocation tests are separate evidence; neither adds a Surface container connector. The fork-outcome study is also separate: its two-bit adapter does not change the production fork ABI.

The later `JoinPlan` study at `08ad40e` checks heap-only workers and four continuations, selecting only the outcome bits needed by their destination identities. Its theorem assumes ordinary child returns represented in a common valid world. This separately scoped experiment does not add a production fork instruction or Surface fork connector; faults, progress and emitted-C refinement remain separate.

Typed Core calls may pass byte-view actuals as `view[offset,count]`. All bounds are read and checked before argument transfer, with the preflight failure and callee refusal sharing one admitted edge. Normal returns restore complete parent descriptors. Existing parent authority and host-entry alias checks remain; disjoint windows do not permit duplicating a mutable actual. Containment and loan-compatibility theorems have explicit parent-validity/bounds premises; native/interpreter correspondence is exercised separately. The C ABI is unchanged. Surface S-LIBRARY-003 now connects one explicit read-only byte root and half-open call windows; mutable, stored and returned slices remain outside it.

A typed private record or resource may prefix a field with `read` to permit a scoped immutable `ref.field` projection outside its defining module. Each nested projection needs its own grant or ordinary visibility. Packing, unpacking, mutation and reference escape keep their existing restrictions. This supports resident-key inspection without adding a Surface reference connector.

Core may select a private merge/weave worker with proved access checks removed only after proving the caller's clamped endpoints, required owner extents and selected output stores along actual interpreter prefixes. Byte-window calls clear capacity facts; other call sites retain ordinary checks. Public signatures and source-order effects stay unchanged. Frame-size and prefix lemmas retain their arity premises, and do not establish general C-renderer refinement.

Separate-output packed-byte maps accept `reverse` before the input layout. They visit source elements from last to first and write forward, preserving each layout's element byte order and the original captured word for each mapper call. Whole-range preflight occurs before mapper calls or writes; subsequent refusal or fault retains the completed destination prefix. Reverse in-place maps and repeated mutable actuals are rejected, and host-entry overlap checks remain unchanged. The mirrored-index arithmetic theorem and reference/native replays are separate evidence. This adds no Surface map syntax or connector.

## Checked resource declaration query

**Status: query-only Surface adapter implemented and independently replayed; current Surface resource and cleanup limits are described below.** The Core team owns the query over its checked program. `./surface/vive core-api FILE [--within] [--lake PATH]` invokes that query through a thin adapter and preserves its JSON projection. It does not reconstruct visibility, resource representation or custody from raw text. The [frozen cursor facts](tests/resources/interface-facts.json) state independent expectations, not a proposed serialization schema.

The adapter must preserve:

- Visible procedure/type identity in the caller's import context, including the nominal identity of a private resource in a public signature. Private fields and procedures stay inaccessible.
- Formal declaration order, resolved type and entry occupancy, plus each ordinary exit's occupancy. A finalizer may consume on error; a refusal may retain the owner. These have different obligations.
- A returned loan's declared source and type. Query inspection preserves loan/generic shapes even when Surface cannot yet lower them. Future lowering must reject unsupported shapes explicitly; reducing them to words would erase their contracts.
- The relationship to the checked declarations actually used by lowering. A cached summary is not admission evidence. Query/emission consistency must be checked before a source-import connector is called complete; this guide does not claim an immutable source snapshot already exists.

Core remains the final admission authority for every generated procedure. The query does not grant host execution permission, attest a foreign implementation, prove a terminal external action, or specify trap/cancellation handling. A separate library/Surface policy selects cleanup, error pairing and transfer behavior. No runtime metadata registry is required by this interface.

The first adapter is query-only. The [independent query replay](tests/interfaces/README.md) covers the existing cursor library and a separate module-private resource, including hidden leaves, consuming error exits, retained refusals and declared loans. Invalid Core programs fail before any usable contract is returned. A postimplementation record-wrapper witness confirms that `resource: false` does not imply disposability. The following source-import/cleanup slice needs its own full-flow tests; a passing query test is not a working `using` implementation.

The [synchronous exit control](tests/resources/README.md#early-returns-and-modeled-traps) already separates early returns, ordinary errors and modeled domain traps. It uses a provider-owned representation and observes native close events independently of the result. The first cleanup policy admits one owner and a consuming finalizer. A modeled trap finalizes once and stays a trap with caller outputs untouched, even if closing reports an error; the provider trace records that error. Actual machine faults, suspension/cancellation, nested dependency ordering and arbitrary resource families remain separate work.

### Experimental checked word-library calls

S-LIBRARY-001 uses one `--core-library` for private explicit scalar Result or
named `Ok`/`Err` declarations. The named profile has zero to three scalar fields
per exit, in Core formal order; empty alternatives carry no payload word.
Named field arity is exact. Existing scalar Result singleton reconstruction
remains separate. Named explicit instances, generics, loans and views retain
their separate profiles.

Exact input names identify Core actuals. Arguments are copied in Source order
into distinct snapshots, including repeated bindings. Ordinary word callees may
mutate or consume these copies without changing caller bindings. Every selected
output is captured before restoration/drop, active domains are guarded even for
ignored results and inactive padding is zero. Owner/transition profiles retain
their narrower scalar-retention rule. Core refusal becomes Source `Err`; Fault
unwinds, and invalid inputs/payloads trap without native result publication.

Normal CLI/context/edit routes and bounded module bindings select the same word
profile. Public type closure, nominal identities and private provider provenance
remain checked. Relative imports require final Core admission/export. API
fingerprints describe contracts; provider-bound revisions include loaded closure
text and canonical targets. Neither freezes dependencies or grants host access.
Exact declaring-module foreign grants remain required; Reference foreign
execution remains unsupported. The [normal qualification](tests/libraries/multi-output/admission/CANDIDATE.md)
retains complete behavior/refusal receipts at their actual pins. Core source,
ABI and theorems are unchanged. Standalone entries, richer host transport,
borrowed bytes and general resource/concurrency remain outside this word-only bridge.

Declaration queries refresh Core dependencies under an OS lock before reading
metadata. Native library builds refresh the query tool once per original/staged
pair and run Core on both providers. Each publication check starts a fresh pair
and resolves both import trees again. A failed refresh publishes no facts. Direct Lake builds still need
checkout coordination; rebuild Reference and native tools separately after IR
changes. `--core-query compiled` selects the optional declaration executable;
interpreted queries remain the default. Neither mode freezes provider source or
replaces final linked admission. See the [query comparison](authoring/declaration-query/README.md)
and [refresh replay](../docs/spec/results/surface-query-refresh.json) for original
conditions, holdouts and mutations. Anchor metadata describes the exact slot that
must remain live; reporting it does not admit anchored Surface operations.

## Bounded read-only byte connector

[S-LIBRARY-003](spec/SPEC.md#s-library-003) separately admits one explicit
`view input:Bytes` per function, whole-root and half-open-window Source helper
forwarding, and windows into checked private Core prototypes. Declared types named
`Bytes` retain their identities. Core bindings retain the root on both ordinary
exits and transport only bounded named scalar outcomes. Before-entry window
refusal cannot invent a provider error payload; invalid returned fields trap
even when ignored.

Normal Source window endpoints may be exact integer literals without a nominal
numeric domain. Nonliteral endpoints keep ordinary inference and intermediate
guards; runtime bounds checks remain before later argument effects. The
[literal-position qualification](tests/libraries/borrowed-bytes/syntax/POSITIONS.md#qualified-normal-source-extension)
uses the same existing Core word/window transport, including wide-literal
refusal on tiny guarded buffers. Raw/internal profiles retain their old rules.

The [helper-window qualification](tests/libraries/borrowed-bytes/helpers/README.md)
uses existing checked Core call frames so nested windows stay relative to their
immediate parent and ordinary returns restore that parent. When a selected entry
reaches a helper-window call, both requested call strategies use shared Core
procedures; `--calls inline` does not guarantee body inlining for this feature.
Unrelated entries retain their existing output. This changes normal Surface
admission, with no new Core operation, grant or ABI.

The native entry uses Core's existing pointer/count ABI and disjoint result
words. The host keeps input storage live for the complete call. Empty views,
invalid extents, aliases and exact declaring-module foreign grants retain Core's admission/publication rules. Reference foreign execution remains unsupported.
The [normal qualification](tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md)
records actual tools, edits, dependency revisions, declaration neighbors and
Reference/native observations. No Core implementation, grant or ABI changed.
Mutable/stored/escaping views, resource mixtures, standalone byte entries and
pure export groups remain outside this connector.

The separate S-LIBRARY-012/013/014 mutable-byte profile admits an explicit edit
root, ephemeral mutable windows and readonly call loans. It preserves a distinct
internal mutable type and requires exact retained `mutbytes` provider formals.
Every downgrade crosses an actual `bytes` adapter or readonly helper frame,
including bare/nullary calls. Actual Core refuses writable providers behind
forged readonly metadata. The parent descriptor and edit access are restored on
ordinary return; prior writes are not rolled back. See the
[reborrow evidence](tests/libraries/byte-reborrows/EVIDENCE.md) for the finite
Reference/native, provider-admission and separate public-tool gates. No Core
source, ABI, review-lock or native theorem change follows. Mutable module reuse
is a separate frozen candidate under #369, not part of that completed gate.

The [read-only word-span connector](../docs/research/readonly-word-spans.md)
uses Core's existing span host profile separately. Local implementation
`07f7fd7ed` selects explicit unshadowed `view input:Words` and preserves
`kind:span` plus element counts. Its bounded full-flow qualification uses actual
integrated Core tools and separate value, host, editor and mutation gates;
see the [receipt guide](tests/libraries/word-spans/README.md). Its raw carrier elements
do not widen Source scalar domains or certify a narrower domain for every input
element. No Surface span spelling or admission follows from the byte connector.
The first step needs no new Core operation; returned collection loans
and the separate host-record/traversal interfaces retain their own contracts.

## Experimental opaque-owner connector

[S-OWNER-001](spec/SPEC.md#s-owner-001) uses the existing typed-storage call and
nominal-local rules. Each private opaque ordinary nominal may bind direct
acquisition, retained `edit` calls and consuming `take` calls. The finalizer is
selected explicitly in `resource H using finish;`; its only input is that owner,
and both ordinary exits consume it. Public exports still carry words only.

The source checker tracks owner identity and branch custody; final linked Core
checks all emitted joins, calls and exits again. Ordinary finalization and error
combination remain explicit Surface code. A modeled arithmetic/domain trap or
checked Surface-helper trap while the owner is live calls the selected finalizer
once, then publishes no caller output. A consuming call marks custody gone
before guarding its output. No generic `drop` substitutes for protocol cleanup.

Core's nominal `anchor` names the required referent type. A formal's
`loanFrom` names its source view or single returned-loan origin;
`loanFromAny` names every possible origin of a returned reference or slice.
For paired positions, `pairedFrom` gives ordered formal source names and
`pairedRoots` gives the nominal's ordered root types. `loanFrom` is null and
`loanFromAny` is omitted in that paired case. Alternative-origin results omit
`pairedFrom`. `pairedFields` names the role fields
only where the caller may pack or unpack the nominal. These are dependency
facts, not construction or export grants. A null `anchor` alone does not rule
out a scoped dependency. This first binding excludes anchored, paired and
borrowed owner shapes; query inspection preserves their fields even when
Surface cannot lower them. Binding explicitly rejects non-null `loanFromAny`,
`pairedFrom` and `pairedRoots`, as well as the original single-anchor/origin
facts; null `loanFrom` is not a claim of independence. The nominal resource flag is not an implicit-disposal
oracle. Generic,
host-owned and representation-exposing types remain outside this profile.
Query metadata supplies no fault-freedom proof: Core Fault, native failures,
process death, cancellation and remote completion retain separate boundaries.
Foreign execution still requires the provider's exact declaring-module grant.

The [replay guide](tests/resources/owned/README.md) preserves the thirteen-case
hand-Core oracle and labels later invalid-payload/helper/argument holdouts
separately. [Evidence](../docs/spec/results/surface-owners.json) records source and
actual tool-build bases; passing finite cases does not prove general refinement.

## Immediately matched owner transitions

[S-OWNER-002](spec/SPEC.md#s-owner-002) binds a private Core procedure with one
consumed input and one returned opaque owner slot live on both exits. The two
nominal types may differ. `Ok` and `Err` each bind the same output type, optionally
with one scalar payload. This is an ephemeral call result, never a copyable
outcome or public ownership ABI.

Bind the returned owner and its terminal handler before any returned-word guard.
A trap after close must release the held cursor, then settle its transaction;
it cannot reuse the consumed live-cursor handler. A trap during argument
evaluation still belongs to the original input. Core's ordinary exit chooses
the arm even for error zero. Foreign authority remains attached to the original
declaring module. Query occupancy does not prove a provider's physical identity
or external effects. Retained-input refusal, differing returned slots, multiple
owners, loans and cancellation need separate profiles and independent tests.
See the [transition guide](tests/transitions/outcomes/README.md).


## Retained-input refusal

[S-OWNER-003](spec/SPEC.md#s-owner-003) admits the existing Core shape with an
input consumed on success and retained on refusal, plus one new output produced
only on success. The old Surface name ends on both edges; the selected arm binds
one actual owner slot. A retained slot is renamed, never copied. Its terminal
handler is active before any scalar guard, including a discarded cause.

The [direct-open corpus](tests/transitions/retained/README.md) explicitly aborts
on refusal. It does not infer retry or unchanged contents. The complete cold
source is slightly larger than the preceding wrapper-based client; the evidence
is a bounded custody/interop result, not a token-efficiency acceptance result.
Ownerless success, multiple owners, loans and cancellation remain separate work.

## Private retained-owner helpers

[S-OWNER-004](spec/SPEC.md#s-owner-004) uses existing Core typed formals live on
both exits for one private explicit `edit` input. Nested calls move/restore the
actual through Core's call machine; inline lowering aliases its slot. The helper
returns a modeled trap with custody retained, and its owning caller finalizes.
Ordinary `Err(0)` stays ordinary outcome data. No public ABI or instruction changes.

Surface rejects consumption, copying, replacement and a second acquisition in
the helper. Occupancy alone does not prove physical instance identity. Native
observations and an admitted swallowed-trap edit independently test that boundary.
This does not admit private `take` bodies, public owners, loans or cancellation.

## Retained-owner loops

[S-OWNER-005](spec/SPEC.md#s-owner-005) preserves source owner bindings on loop
conditions, back edges, breaks and continues. It emits existing Core branches
and typed calls. Returning paths follow the function's custody obligation: an
edit helper retains; an owning caller may consume and return. The separate
zero-iteration exit keeps the entry cleanup handler. No Core instruction or ABI
changes. The historical empty-loop refusal is explicitly promoted to admission;
all other original source refusals remain. No termination, cancellation or general
native proof follows from the [finite replay](tests/resources/loops/README.md).

The bounded copyable three-field extension uses the same ordered word transport:
up to four distinct result slots (tag plus payloads), with inactive words zero and
all outputs untouched on a trap. The [three-cause corpus](tests/structured/three-causes/README.md)
keeps its actual tool provenance. No borrowed/resource interface or Core-library
multi-payload output is added; owned outcomes retain one owner plus one scalar.

### Two nested owner obligations

S-OWNER-006 admits four directly acquired ordinary live unanchored owners while keeping each external call's
single-owner shape. Consumption is LIFO; retained editing may select either live
binding. Continuing joins and loop edges agree on ordered custody. Generated
cleanup uses the remaining live continuation, including after both branches have
consumed all owners. A refused second acquisition retains the first obligation.
This uses existing typed Core locals/calls/joins; there is no new Core operation,
public owner ABI or automatic ordinary cleanup policy. See the [independent
full-flow cases](tests/resources/nested/README.md). Core/native/provider faults,
cancellation, paired dependencies and broader resource graphs remain excluded.


### Private resource modules

[S-MODULE-003](spec/SPEC.md#s-module-003) resolves private Surface nominals and
finalizers before emission. The one explicit checked Core provider supplies the
original resource/procedure names and declaring-module identity; an import
alias cannot substitute them. Public wrappers accept scalar inputs and return
closed copyable values. Both emitters retain ordinary Core admission, exact
foreign grants and the existing owner bounds. No Core operation or ABI changes.
See the [physical-owner replay](tests/modules/resources/README.md). Public custody,
imported owner transitions and borrowed providers remain outside this boundary.


The [bounded vector integration](tests/collections/vector/README.md) uses an
ordinary nongeneric opaque Numbers resource around Core's `Vector<word>`.
The adapter and retained-owner loops follow existing word/custody rules; they
change no Core admission or Surface representation contract. Real allocation,
refusal, relocation and cleanup observations qualify this particular path.
Core's generic element API remains behind the adapter; this is not general
Surface collection/generic/borrow support. Both paired references remain
compatible without a new rule or review-pin refresh.

## Reusable resource module boundary

D46/C45 records S-MODULE-005 without changing the reviewed Core interface.
The Surface defining module selects an explicit checked terminal binding and
alone may bind Core operations over that resource. Importers use public
operations or retained-owner Surface helpers; equal physical layouts do not
merge resource identities. A private finalizer remains callable by generated
cleanup, not by an importing source expression. Public resource signatures are
Surface-only and do not widen standalone/callable host transport. Existing Core
admission and any declaring-module provider grant remain required.

The [qualification contract](tests/collections/opaque/PROTOCOL.md) includes the
original private-constructor forgery and independent client. The post-inference
check preserves explicitly declared owner type/access; it does not infer new
custody modes. Source tests and the [finite native receivers](tests/collections/opaque/README.md)
pass; their original source/tool pins and failed harness attempts are retained.
Anchors, phase-indexed/split owner results and pending-operation trap responsibility
must receive their own contract before any asynchronous Surface connector.

The explicit word-instance selector rejects a nonempty or malformed
`finiteDomains` declaration. Core's experimental finite float families are not
word-polymorphic helpers; substituting `word` must not erase their constraint.
This defensive boundary does not admit float Surface types, private lexical
families or their generated instances. A future binding must preserve the
defining module's authority, validate the finite argument domain and still pass
ordinary Core admission. Public wrappers alone do not supply the missing float
source/transport profile. D47/C46 and the admitted word-only contract are unchanged.

The internal `operation_calls` projection preserves one exact retained word-slice
root, closed opaque phase types, ordered formal roles and both whole exits. Its
slot identities distinguish equal-looking views. The bounded private typed-unit
terminal route below uses its one-view, one-duty, both-exit consuming shape.
Whole-operation forwarding additionally preserves complete split-return plans;
neither route grants disposal, private construction, fault or host authority.
The [source neighbors and query
checks](tests/operations/source/README.md) preserve the broader pending boundary.

### Private incoming-duty units

`emit-core-unit --entry NAME --core-library FILE --output FILE` emits a private
`surface_NAME` Core procedure from one private Surface module. Two explicit
source parameters identify the retained `view` and its dependent `take` duty;
the checked provider supplies their physical types and exact anchor. Parameter
order does not select the dependency. The terminal's full formal roles and
ordinary exit masks must match; its outputless exits reconstruct declared
singleton Result payloads without merging success and refusal.

The duty has no automatic finalizer. Every ordinary source exit consumes it;
arithmetic/conversion and other calls while it is pending reject. Checked local
values and comparisons add no trap edge. A modeled trap after consumption takes
Core's ordinary `err`, retains the view and publishes no result words. Missing
or repeated consumption, copied duties, foreign private issuers and substituting
an equal-range sibling view reject. Core admits the complete generated graph.

This route does not change `emit-core-export`, standalone execution or native
host transport. No source constructor, imported pending resource, split owning
return, cancel/wait policy or asynchronous adapter is added. The [frozen receiver
and independent peer control](tests/operations/retire/README.md) keep their source,
reference, native and provider-refusal evidence separate.

### Private whole-operation forwarding

A standalone module may declare `finish = core.target_first(value:0);` using an
explicit checked `--core-library`. An existing Surface import named `core` keeps
its ordinary meaning. Otherwise this qualifier selects the provider, and the
module admits only private forwarding declarations with no imports or local
types. General bodies, public entries and imported operation units reject.

Every word role must be an incoming value retained on both ordinary exits and
bound by name to a literal in `0..4294967295`. Remaining roles have their complete
closed types, order, entry/exit occupancy and exact root dependencies. The one
`slice<word>` root remains live on both exits. Opaque ordinary nominal roles may
be phase-indexed; alternate/paired/projected dependencies, constructible or
host-owned nominals, generic procedures and finite families remain unsupported.

The emitter uses private local words because retention does not imply read-only
access. The provider may update them; the wrapper drops them on both exits.
Success and refusal flatten directly to separate typed Core slots. For
`target_first`, success returns backing plus LateAck; refusal returns the
original Read<Both>. Both spend the target receipt and retain the exact view.
No scalar Result tag, stored product, runtime allocation or third trap edge is
introduced. Ordinary Core admission remains mandatory.

Selected structured context lists complete roles and an omission count.
Full-source context includes a contract for every alias it displays. Neither
format treats its source revision as a provider/compiler pin. Ordinary public
`api`, standalone execution and host exports stay closed to these private units.
The [source and receiver guide](tests/operations/split/README.md#private-source-forwarding)
keeps source admission, native behavior and external-completion guarantees distinct.

### Distinguishing declaration rejection from tool failure

The coordinated query status contract reserves **65** for parsing or checking
that rejects an already loaded Core program. Surface consumes that status only
from the declaration execution stage, after a successful dependency build. It
reports `status: rejected` with `S_CORE_REJECTED`, the queried dependency path and
the bounded original Core output. It does not invent a Surface line or column.
Normal Surface CLI rejection exits with 2; context inspection retains its existing
error exit convention and now reports the rejection category explicitly.

A failed Lake build, even if it exits 65, remains a tool failure. File/import I/O,
usage, signals, unknown exit codes, timeouts and malformed success JSON cannot
publish checked declarations. The ordinary Surface CLI keeps exit 3 for these
failures. Earlier Core tools that return 1 for every error retain the conservative
tool-failure classification. No diagnostic-text heuristic upgrades them to a
source rejection. This changes no source admission, custody or host ABI.

The Surface transport and CLI controls are implemented in
[test_core_rejections.py](tests/component/test_core_rejections.py). The [actual combined qualification](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/declaration-status.json)
now passes 31 Core/Surface/context receipts at matching `a2b606b8` tools,
including the unsafe pre-settlement LateAck provider, both query engines,
missing input/import and preservation of previous output/map artifacts.
The unit failure controls remain separate from those process observations.

### Current Core targets for later Surface admission

The public Core handoffs through `a4ee85ad` add targets below. Their availability
does not admit Surface source or change the existing tag/payload pointer ABI.
Read the current paired Core rules and inspect the provider before lowering a
new connector. Peer performance reports retain their own source/tool pins.

| Core target | Surface obligation and phase |
| --- | --- |
| Exact implementations of ordinary generics | S2: emit the generic call and let Core select its defining-module binding. Preserve the selected route's custody/effects. Do not add runtime type tags or duplicate this selection in Surface. |
| Two checked child ranges, resident edits and sibling reads | S2/S5: preserve parent identity, endpoint order, child-relative bounds, completed writes on refusal and the original owner on return. Derived views must end before conflicting access. General source connectors remain pending. |
| Joined incoming `span`, `slice<T>` and `ref<T>` readers | S4/S5: retain backing through synchronous joins, ordinary refusal and launch denial. Use actual Core inference for scalar requirements, including recursive forwarding; owning payloads and worker effects need their own checks. General Surface worker syntax remains pending. |
| Octet buffers and original-string byte views | S2: consider typed storage only with bounded construction/widening and exact owner ties. This does not narrow existing word ABI transport or implement general Surface byte collections. |
| Ordinary checked byte scans and map loops | S2/S6: emit their original instructions and exits; Core recognizes supported shapes. Preserve first refusal, completed stores and final observed byte. Avoid source annotations solely to request a backend optimization. |
| Optional C11 value-result carrier (`--value-root`) | S5/S6: compare through a separate ABI experiment. False results zero the value carrier; existing Surface trap output pointers keep their sentinels. Caller wrappers, linking, complete size and error observations must count before any ABI selection. |

Core's new proofs of least generic worker requirements, read-chain exclusion
and defined disposal summaries apply to their modeled conditions. They do not
prove foreign completion, physical resource release or native renderer
correctness. Keep those independent histories and real adapter tests.

The fresh local `declarations` build at `3df39c64` exposed a missing `Ty.octet`
case in the projection encoder. Mogball's exact repair is applied at `f6d33b76`.
Both query engines now preserve `u8` and nested `slice<u8>` metadata, while
Surface word binding rejects both. The pre-repair tool failure preserved prior
Core/map artifacts. A tool failure must not become a source rejection, a stale
metadata fallback or an implicit grant of Surface octet support.

## Selected host-schema metadata

`./surface/vive core-api PROVIDER --select ENTRY` retains named host-record
schemas transitively, including records beneath host-slice elements and retained
envelope facts. Provider order and every selected metadata field remain intact;
missing, ambiguous or malformed visible dependencies refuse. An opaque schema
stays opaque. The selector does not infer dependencies from arbitrary unknown
name-shaped fields.

This repairs metadata completeness under existing VC-012 query preservation.
Both language specifications and Core's projection, visibility, host ABI and
execution rules remain compatible; no language rule changes. Core's
`constructible`, `valueInput` and field metadata do not grant Surface host-object
construction, ownership or execution authority. Host-record language admission
and the original-object ordering connector remain separate work in
[#74](https://github.com/vive-code-lang/vive/issues/74).

The subsequent [checked host-kind addition](../docs/research/host-kind-metadata.md)
reports optional `hostView: true` directly from actual host declarations,
including empty or unused ones. New host admission requires that exact checked
marker and the complete public schema; ordinary shapes, `constructible` and
old-tool omissions confer no host authority. Paired draft.83/contract94 records
this query-only extension without changing checking, layout or native ABI.

The [independent selection contract](tests/interfaces/host-selection.json) and
[pre-fix checked query](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-schema-selection/baseline.json.gz)
retain the four-record omission. The repair preserves ordinary nominal/scalar
selection and existing declaration facts. It is query-only evidence, not a
Surface-authored ordering algorithm or a runtime/copy-cost result.

The [qualified query receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-schema-selection/candidate.json.gz)
and [summary](../docs/research/results/host-schema-selection/summary.json) record
seven actual commands through both engines, all 1,178 Python tests and separate
focused/optimized checks. Unknown selections retain the existing tool-error
protocol. That metadata-only run includes no host execution.

The subsequent [borrowed-host controls](tests/host-ordering/README.md) exercise
Core directly: 60 fresh Reference observations at `de3bcff20` and 120 native
Rust observations at `5074055ad`, with matching Core tools built at `9edab289d`.
Direct native false tuples preserve retained error words; public Reference
false outputs remain empty. Explicit checked captures expose those internal
fields. These controls do not admit host inputs into Surface or change either
specification's semantics. Source forms, selected-output guards and helper
forwarding require their own frozen contract and full-flow gate.

## Explicit Source host inputs

The bounded development bridge at `2f6b6990b` checks explicit whole
`view input:host Record` identities against the complete checked public
`hostView: true` schema closure. One provider and exact retained `val` formals
supply physical Core kinds; Source domains of the same spelling remain distinct.
Both inline and shared emitters forward typed roots without scalar copies or
cleanup. Closed API/context replies retain the relevant schema and access facts.

Paired S-LIBRARY-005/D84/C95 changes no Core implementation, native ABI, grant,
visibility or theorem. Its first guarded Source runtime replay passes 74
case/input histories through 148 Reference and 296 native observations. Editor,
target and mutation gates remain pending; earlier Core-only controls keep their
own pins.
Construction/projection, stored or escaping hosts, implicit inputs, generic
provider aliases and builtin byte/word/resource mixtures remain outside this
first bridge. [Implementation and next gate](tests/host-ordering/README.md)

## Integrated Core checkpoint

The ordinary main integration at `d849cd99a` preserves the callable word masks,
`val` inputs, foreign grants and Surface custody boundary. All six Core build
targets and the selected copied-owner/bounds checks pass. A fresh 56-history
Surface/native O2 smoke passes across inline, shared and handwritten Core.
[Exact scope and restored evidence](../docs/research/results/surface-count-resource/integrated-Core-summary.json)

Paired draft91/contract102 documents `vive_allocation_policy` as a reserved C
wrapper symbol for banked/copied-owner export. Choose another C symbol; the
Core procedure name need not change. Positive/negative public export fixtures
and full selected spec conformance pass. Core optimization facts grant no new
Surface numeric, host-validity, resource or performance guarantee.

## Nominal variant results

The normal provider query describes visible alternatives with their payload types. A Source sum binds by case name and payload, including closed generic Core types. The executable B-tree caller stores the actual replacement result and matches it later. The ticket caller keeps an owning variant across a domain guard. Its failure path settles the active resource before returning to the host. Both inline and shared exports exercise these paths. [Sources and replay](tests/libraries/variant-results/)

S-LIBRARY-011 initializes leading captures through one checked record index.
Failure clears temporary receiver handles before only previously initialized
captures; the failed destination stays vacant. Existing typed Core operations/
frames suffice, with no ABI/source lock change. See the [independent gate](tests/host-fields/captures/indexed/README.md).

S-NUMERIC-001 uses existing unsigned Core word operations and explicit carry/high
product guards for ordinary full-word named domains. S-TOOL-001 changes only large
Surface tool JSON presentation/fingerprints, leaving raw Core observation JSON and
ABI intact. Count/rawadapter/capacity limits stay separate. The [full-word gate](tests/numeric/full-word/README.md)
qualifies actual pointer/by-value transports separately and confirms portable
product selection; Core source/review lock and native proof boundary are unchanged.

S-NUMERIC-002 lowers /,% through existing divmod with two fresh vacant temporary
words. Only the selected result gets a Source domain guard; scratch settlement
keeps zero refusal compatible with existing trap cleanup. The [division gate](tests/numeric/division/README.md)
separates original math/host histories and informed loop composition. Core/wire/
ABI/review lock and count/capacity permissions are unchanged.

S-LIBRARY-016 lowers readonly Words helper windows through existing local
span.open/call/drop frames. Private helper output carriers remain live on both
ordinary exits; release the child before propagating the same success/trap edge,
without provider outcome decoding. Geometry precedes later arguments; opening
follows them. Nested windows use immediate-parent coordinates. Affected inline
requests use checked shared procedures. Core source/ABI/review lock remain
unchanged; finite [helper controls](tests/libraries/word-spans/helpers/CORE.md)
do not establish Fault-finalization or general native refinement.

S-LIBRARY-017 admits exactly two explicit-wrapper Words window modules after
complete original/current Linked authority checks. Canonical public contracts
and exact provider names use existing bindings. No provider/helper lowering,
Core operation, ABI, grammar or reviewed lock changes. The module gate explicitly
reuses earlier numerical histories/Core baselines; new integration observations
are not new holdouts or native/Fault theorems.

S-MODULE-008 derives whole-root readonly Words aliases from direct public defined
Source targets, preserving exact target order/contracts and an unbound root.
Original/current Linked target authority and generated arguments are rechecked;
unrelated scalar aliases retain their existing path. Calls use existing typed
span/word transport, including scalar inputs before the span. No Core operation,
ABI, grammar or reviewed-lock change. Window forwarding remains excluded. The
[alias gate](tests/libraries/word-spans/forwarding/README.md) separates projected
reused tapes, pre-repair/compatibility runs and final qualification.

The all-marked count/scope composition uses the same calls/slots/finalizers.
It admits two to four lexical markers in actual count-bearing functions only
when every graph acquisition is marked; while-only and unmarked forms retain
older bounds. Both compact and informed propagation clients preserve the explicit
selected API and admit13 Core procedures in either mode. Each separate
[qualification](tests/resources/count-four/scopes/README.md) now passes26
Reference/52 native observations at `573e169d9`, with runner/supervisor0.
No Core ABI, source-lock, provider authority or default policy changes.

S-RECORD-006 adds pure public plain-record callable boundaries through the same
word formals/value-root headers. [Native packet](tests/records/native/README.md).
A canonical entry plan allocates both emitters and supplies factored native_words
parameter intervals/formals plus record_words field offsets against logical
record schemas. Singleton/Bool leaves remain one guarded word; all inputs are
checked even when unused. Scalar-only API/emission bytes stay unchanged; eligible
record API fingerprints intentionally change and must be refreshed. Standalone
record JSON, record-bearing outcomes and provider/resource/view/host mixtures
remain outside this boundary. No new Core operation or source-lock change.

## Call-scoped queries over ordinary nominal resources

The provider view adapter revalidates an existing finalizer-derived carrier with
its catalog's ordinary-owner rule. In addition to word buffers, it admits closed
ordinary nominal carriers with word arguments. Host-owned, anchored, paired and
constructible carriers remain outside this adapter, including seeded mappings.
The checked reference must match that exact carrier, stay live on both exits and
publish only scalar words/singletons without loan metadata. Source nominal and
finalizer identities stay distinct when physical carriers coincide.

Lowering opens a reference over the original home and drops it on both ordinary
continuations before result guards or cleanup. Existing readonly forwarding and
native owner-entry boundaries remain. The [independent nominal-view packet](tests/resources/nominal-views/README.md)
uses genuine opaque deque readers; its exact execution scope must be qualified
separately from earlier word-buffer queries. No general lifetime, host admission,
global-purity or fault-unwinding guarantee follows from this adapter.

The [qualified nominal-view scope](tests/resources/nominal-views/QUALIFIED.md)
records the matched deque histories, exact Source fences and original failed
fixture-count replay separately. The same carrier type does not imply either
Source nominal equivalence or aliasing of two allocated objects.

A bounded opaque-module count helper may retain one ordinary resource in view
mode as well as edit. Canonical family/finalizer, explicit signatures, one-owner,
readonly, scope and budget checks remain. The index uses the endpoint's exact
nominal type; no bound by collection length is inferred. The
[readonly count qualification](tests/iteration/readonly-count-helpers/QUALIFIED.md)
keeps real read refusal separate from early return. Production find remains unchanged.

## Private explicit-view resource type inference

S-INFER-008 resolves one eligible private explicit-view formal's exact Source
ordinary resource type before ordinary body checking/defaults. Existing discovery
may transport that resource fact only to its original eligible formal cell; the
prepared selected finalizer must take the exact nominal and return scalar Result.
Public/provider/generic, other modes and resource results do not gain inference.
Scalar value input inference remains separate and unchanged.

The original omitted annotation, explicit view mode and formal token remain.
There is no AST filling, count-profile widening or carrier-based Source nominal
equivalence. Existing concrete signatures, retained duty identity, readonly
edit/take guard, reference drop and complete Core admission enforce the body.
No Core operation, native ABI or ownership permission changes. The
[private-view qualification](tests/inference/private-resource-views/QUALIFIED.md) records actual
explicit/inferred evidence; it is not a global purity or native-refinement proof.

## Ordinary Source word deque module

S-LIBRARY-030 binds existing deque_init/push_front/push_back/pop_front/pop_back,
len_ref/capacity_ref and deque_drop word instances through ordinary std.deque.
The exact opaque carrier and selected Source finalizer preserve acquisition,
retained edit, immutable query and consuming release contracts. Scalar push
arguments remain snapshots; successful pops publish fresh words. Ring capacity
policy remains deque-specific; equal ranges do not merge module nominals.

No Core/compiler/lowerer/ABI or provider authority changes. Public Source owner
contracts remain separate from native owner-entry transport; no iterator, clear,
generic/owning-element or escaping reference API is added. The
[deque module qualification](tests/stdlib/deque/QUALIFIED.md) records eight new
literal histories at its own pins, separately from earlier direct-deque/S029
controls and accumulated regression evidence.

## Concrete word-vector replacement

S-LIBRARY-031 uses a concrete Core standard-library word helper, not an expanded
provider output convention. The helper copies index/item into locals, exchanges
the local item through existing checked buffer operations and publishes the old
word in a fresh success-only output. Source index/item remain immutable values;
the original owner remains edited/retained on both ordinary exits. Bounds refusal
leaves contents unchanged and creates no success word.

Core library source changes while Core language/checker/IR, compiler, binder,
lowerer and native ABI stay unchanged. Generic owning exchange, borrowed output,
live-input result publication and extra-owner permission remain excluded. The
[replacement cohort](tests/stdlib/vector-replace/QUALIFIED.md) records eight new
finite literal histories at separate pins, without relabeling earlier mutation,
query or accumulated full results or asserting later-effect rollback.

## Disjoint mutable byte task captures

S-TASK-002 targets existing checked mutable-byte argument windows and five-way
parallel dispatch, as in Core's joined-bytes paint_split/paint_halves procedures.
Surface must establish one incoming edit parent, canonical unchanged/unshadowed
extent:Index := Index(input.len), child-right/foreground-left windows with the
same checked split snapshot, all geometry/domain checks before launch, distinct captures,
closed worker write footprints and parent custody through join. Every opened
child must end before selected result guards/publication or parent reuse/cleanup.

The existing one-child/foreground/immediate-await and spawn/result contracts stay.
Ordinary Source Err is data; worker trap and no-start launch refusal keep their
existing distinct dispatch policies. Writes persist without rollback or implicit
serial retry. The readonly connector is unchanged. Complete Core admission and
real [byte/canary/join qualification](tests/concurrency/disjoint-byte-workers/QUALIFIED.md)
remain necessary; shape checks and final arrays alone do not prove native join
ordering, global alias/race safety or fault quiescence. No Core/runtime/ABI,
extra-root/resource/nested/escaping or general interval permission is added.

## Imported mutable workers and post-join parent access

The [S-TASK-002 module study](tests/concurrency/disjoint-byte-modules/QUALIFIED.md)
uses existing public Source worker imports and original-parent read/store after
await. Public domain identities and private implementation visibility remain
module contracts; import visibility does not replace loaded-body mutable/copyable
closure checking or grant providers/resources. Parent access occurs only after
worker settlement and child-window restoration under the existing rules.

The study reuses eight original contexts with distinct postjoin-byte expectations;
it does not rewrite the standalone oracle or claim new independent inputs. No
compiler permission, semantic edition, Core/API-schema/ABI or generic capture
change is introduced. Exact receipt scope remains separate from a global alias,
join-order, race-freedom or native-refinement theorem.

## Explicit result forms for private resource-view inference

S-INFER-009 admits explicit scalar/Bool or nonempty flat named scalar-payload sum
results in the S008 private view-type inference predicate. Result annotations
remain explicit. The exact resource/prepared finalizer fact is still established
before body inference/defaults; the finalizer itself retains scalar Result.
Original private visibility, mode/token/annotation and scope/custody/readonly
checks do not change. No AST filling admits count helpers or selects a family.

The [Count/Bool/Search qualification](tests/inference/private-resource-view-results/QUALIFIED.md)
keeps explicit/inferred treatments and eight reused vector-find input contexts
separate from the original S008 scalar-Result cohort. Concrete calls/guards and
complete Core admission remain authoritative; no new result transport, operation,
ABI, generic/public/mode/result inference or native proof is added.

## Lexical resident word loan boundary

S-LOAN-001 registers one private resident role separately from ordinary finalized
owners and pending duties. The actual vector_get[word] plan identifies the parent
adapter/reference relation; exact Source call/binder and parent DutyId certificates
limit the role to its direct matched fallthrough Ok arm. Intrinsic value projection
is explicitly converted into ordinary numeric snapshots, not a general field or
borrowed-result ABI. Generic/module/loop/escaping loan interfaces stay unselected.

Core receives existing references and ordered drops. Normal arm closure drops
resident then adapter before parent use. An inside-arm trap settles those before
parent cleanup; Err has only the adapter to close. The [resident packet](tests/resources/resident-word-loans/QUALIFIED.md)
separates actual Source/Core gates, copied controls, eight independent runtime
contexts and later sanitizer observations. Neither registered plan metadata nor
free callbacks/sanitizers alone prove the complete compiler or native lifetime.
[Architecture and deferred scope](../docs/research/resident-word-loans.md) keep
broader borrowing proposals separate from the bounded rule and its qualification.

## Private resident implementation in a Source library

S-LOAN-002 keeps Cell and its explicit resident producer private to the defining
library. A public scalar-Result wrapper may retain an incoming view Vector, copy
the word twice and return only after the direct Ok arm ends. The caller's exact
owner remains live and may mutate later; no borrowed descriptor crosses the API.

Resolve/duty-import deferral and module-fact separation only recognize provisional
syntax candidates. Catalog-backed registration and existing exact module/finalizer,
call/binder/parent-duty and readonly/escape checks remain authoritative. Helper
resident/adapter drops precede return or caller trap cleanup. The
[module qualification](tests/resources/resident-word-modules/QUALIFIED.md) reuses
all eight original lifetime objects without new contexts, including inside-helper
and after-caller guards at separate pins. No ownership/Core/lowerer/ABI or broader
ordinary-pending/public-loan/package/loop/generic borrowing permission is added.

## Resident reads in an outer readonly while body

S-LOAN-003 adds a Source admission route for repeated registered resident matches
in an outermost while BODY. The sole parent must be an ordinary policy-free,
non-temporary retained duty of the exact explicitly typed incoming view formal;
checked loop entry/current state and all producer/module/binder origins remain
mandatory. No direct header/nested/count/edit/local-owner permission is added.

Each live Ok arm still falls through without loops/transfers/resource calls.
Normal resident/adapter drops precede later work/backedges; refusal closes its
adapter before a scalar prefix return. Inside-helper trap cleanup still closes
references before the owning caller's parent cleanup. Existing Core reference
vacancy/lifetime and control-flow checks suffice without lowering/ABI changes.
The [new scan cohort](tests/resources/resident-word-loops/QUALIFIED.md) separately
records eight independent sum/prefix contexts, including a guard failing on the
third read after two closed lifetimes. This is not a loop-carried/general loan or
native lifetime/termination proof; earlier snapshot/module pins remain separate.

The qualified scan also exposed a separate scalar isolation defect: a Core val
header is not its verified readonly effect summary. Owning-provider calls now
snapshot every word input, including literals, so a permitted provider writeback
cannot reuse a caller value or require writable literal storage. This preserves
Source value semantics; Core operations and declaration metadata are unchanged.

## Resident reads in an outer readonly count body

S-LOAN-004 additionally permits S003's direct resident match in the outer count
BODY, preserving the same exact explicitly typed retained-view parent/duty and
checked entry/current state. Catalog/module/call/binder/readonly authority and
active-arm fallthrough/drop rules remain. Count captures its endpoint once,
retains an immutable exact-nominal index and the existing latch/snapshot behavior;
no resident crosses the backedge. No new Core operation/lowering/ABI is needed.

The [count gate](tests/resources/resident-word-count/QUALIFIED.md) intentionally
adopts the previous count refusal and reuses eight exact while-scan case objects
with zero new inputs; root callers stay identical. The old failed literal-control
and corrected all-word snapshot receipts remain separate. Header/nested/edit/
locally owned or wider count-resource permission, generic/escaping/public loan
ABI, termination and native-refinement claims are not introduced.

## Production vector find over resident words

The [production find study](tests/stdlib/vector-find-resident/QUALIFIED.md) applies
existing S-LOAN-003 in std.vector: private FindWord/find_word uses vector_get[word],
the direct Ok arm copies and falls through, then equality/Found return runs only
after closure. Public Search/find/get and the get vector_read_word mapping stay
unchanged. Existing source/body dependency invalidation still applies even when
the public API fingerprint does not change.

The implementation retains while. At its qualification revision, imported count
selected a global one-owner budget constraining two-owner callers. S-ITER-005 now
localizes that restrictive budget only; lexical graph/profile selection remains
global and broader per-function scoping remains future architecture.
Eight exact original find contexts are reused, not new histories. No compiler,
Core/lowerer/ABI/new permission or performance/native-refinement claim follows;
older search/resident/full receipts remain at their own pins.

## Boolean vector queries preserve refusal

Ordinary Source contains maps find Found/Missing/ReadRefused to Ok(true),
Ok(false), Err(0). Is_empty uses successful len==0 and preserves len refusal.
Both return Result[Bool,Refused]; a zero payload does not erase the Result tag.
The full public std.vector inventory adds two wrappers while previous selected
APIs/get/provider mappings remain unchanged. Core/ABI/grammar and existing
compiler/ownership permissions do not change.

The [Boolean query cohorts](tests/stdlib/vector-bool-queries/QUALIFIED.md) keep the
normal eight reused find contexts separate from four new genuine checked Core
len-refusal scenarios. Those additional scenarios qualify Source/Core/Reference
only; no native refusal execution is inferred from the normal native matrix.
Frozen predecessor vendors and receipt meanings remain intact. The production
while/profile choice and Source-only native owner-entry boundary are unchanged.

## Function-local projection of count owner caps

S-ITER-005 keeps global lexical count admission and derives a restrictive count
cap only for each actual count-bearing Source body, authored or checked numeric
instance. Effective limit is min(explicit global G, optional restrictive C), while
non-count callers retain G regardless of transitive calls. Count facts are not
name/cache exemptions. Frontend base 4 and the existing global single-count-owner
failure cap 1 remain distinct; raw G cannot increase even when C is larger.

The [independent cap gate](tests/iteration/function-count-owner-limit/QUALIFIED.md)
keeps counted-function two-owner and real parsed/linked raw-cap refusals separate
from ten exact retained-forwarder runtime inputs reused with zero new contexts.
Implicit standalone count4 and imported/opaque count1 profiles retain their actual
limits. No Model/lowerer/Core/ABI, loop/provider/readonly/pending or full-profile
reachability permission changes; existing scalar snapshots and cleanup remain.

## Certified copied returns from a resident arm

S-LOAN-005 certifies each return against its active resident site, exact original
retained explicit-view duty/binder and checked scalar/flat-outcome result. Ordinary
copyable typing alone is insufficient. Evaluate without publication-destination
forwarding, copy all result words into independent homes and run full selected
guards while the resident is live. Drop resident then adapter, restore outer trap
cleanup and only then publish. Untaken return paths keep the live cleanup context;
Err has only adapter closure and match fallthrough is the OR of arm fallthrough.

The [return qualification](tests/resources/resident-copied-returns/QUALIFIED.md)
keeps eight reused find histories separate from three new 7/8 guard cases. It
adopts only earlier conditional retained-view return refusals; local-owned return
and all nonreturn live-arm/escape restrictions remain. No generic/public borrowed
ABI, outer-loop widening, Core operation or native lifetime theorem is added.

## Copied record results from retained resident arms

S-LOAN-006 extends only residentReturnShape with copyableRecordShape: closed,
nonempty scalar-leaf records, nested records included, width at most 256 and no
physical Core carrier. S005's typed return certificate, complete word snapshot/
Aggregate.guardValue and drop-before-publication path are unchanged. No outcome
record payload, nested outcome or owning/borrowed field is admitted. The
[record gate](tests/resources/resident-record-returns/QUALIFIED.md) has five NEW
record-output behaviors despite three reused numeric tuples. No output ABI,
lowering/Core or native lifetime proof changes.

## Copied indexed deque lookup

The additive [std.deque.get gate](tests/stdlib/deque-get/QUALIFIED.md) uses private
DequeWord/deque_word over actual deque_get[word]. Its fresh success-only refword
has the exact deq loan origin; both inputs retain their checked ordinary-exit
contracts. Existing resident/copy-return logic closes references before scalar
publication. Eight original deque cases/outputs are reused without new inputs;
post-read front99 replacement/restoration observes saved scalar independence.
No compiler/build/Core/lowerer/ABI or general borrowed interface changes.

## Checked word hash-map subset

S-LIBRARY-032 binds existing HashMap<word,word> init/len/capacity_ref/insert/drop
through std.hashmap. Actual key/property checks discharge only unconditional
known concrete-word requirements. Strict wire decoding retains conditional,
nominal, binding and opaque selected-call obligations; unknown/malformed entries
refuse. Explanatory defaults do not reconstruct missing source provenance. The
projection remains trusted; no Core machine/library/ABI or global authority grant
changes. Source scalar key/value snapshots remain usable after insert/refusal.

The [five-history qualification](tests/stdlib/hashmap/QUALIFIED.md) keeps original
key-family refusal and direct-versus-wire requirement loss baselines. It observes
flags/len/capacity/allocation, not stored payload after a duplicate without lookup.

## Call-scoped numeric query references

S-LOAN-007 records one checked physical wordViews index for an explicit numeric
value parameter at a private resident producer. Its actual refword input is
retained on both ordinary exits, without loans; fresh output borrows only the
exact owner, not the query. Lowering snapshots the numeric argument, opens
ref.local, and drops query then home on both call exits before Source arms.
Default-empty metadata is omitted in inquiry. Core checks the actual lifetime
graph; this is no Source address/public loan ABI or arbitrary provider-fault
cleanup guarantee. [Qualification](tests/resources/scalar-reference-residents/QUALIFIED.md)
keeps five reused map histories, added lookup assertions and old failed controls
separate. Source std.hashmap.get returns only copied Value/Empty.
