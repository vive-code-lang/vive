# Specification changes

## 0.1-draft.11 - contract revision 10

Surface's S-RESULT-003 implements exhaustive `match` on a direct scalar-Result helper call, with exactly one `Ok` and one `Err` arm. Payload bindings have their arm's nominal type and lexical scope; `_` discards a scalar payload. Only the selected arm runs, and traps bypass both arms. Scalar-returning clients may use the standalone System path; callable clients support both lowering strategies. This fills in existing S0 matching semantics without changing Core instructions, shared runtime contracts, public fingerprints or ABI, so the edition and contract revision remain unchanged. The independent matching corpus was frozen at `ac5355c` before implementation; general Result storage, propagation and resource cleanup remain pending.

Surface now implements direct `return helper(args);` for identical scalar Result contracts under S-RESULT-002. Arguments remain scalar and the call graph remains bounded and acyclic. Both inlining and shared procedures preserve the ordinary tag/payload result and propagate a trap without external output publication. This is additional coverage of candidate S0 call/return semantics under VC-003; existing source, API fingerprints, Core instructions and callable ABI are unchanged. The shared contracts and paired edition are retained. Result locals/parameters, matching, propagation and resource cleanup remain pending.

The 167-input forwarding oracle was frozen at `214d826` before implementation. The [new replay summary](results/surface-forwarding.json) records Core admission/reference execution and Clang/GCC O0/O2/sanitizers, plus wrong-tag mutation and source-edit controls. Existing constructor and scalar replays are separate regressions. The eight frozen combined operation/cleanup cases are expectations only, with no generated cleanup claim. This Surface change does not refresh the reviewed Core revision or reinterpret earlier evidence.

Core typed storage adds `compact.next_back`. Success moves the final unread owner and shortens the interval without creating a front hole. Exhaustion preserves the cursor and leaves the output vacant. Existing loans from `compact.last` exclude transfers from either end. The ordinary Vector iterator uses these rules to return a resource explicitly, consume from either end and recover its remaining vector in order. This affects VC-003, VC-004, VC-005, VC-007 and VC-016.

Core also admits disjoint literal byte windows of one parent at a checked call. Read-only windows may overlap. A pair involving a writer must have provably empty or disjoint half-open intervals, and the existing runtime bounds preflight precedes any callee effects. Variable or overlapping writable pairs remain rejected. This extends VC-005. The published draft.10 IEEE text, its reviewed `f48c20ca` evidence, the Surface Result subset and the host-pair design history keep their original scope. Neither addition changes Surface syntax, lowering or ABI.

## 0.1-draft.10 - contract revision 9

Core typed storage adds explicit binary32/binary64 scalar types, exact bit interchange and sign changes, unsigned-word/precision conversions, four arithmetic operations and explicit fused multiply-add. The ordinary checked graph, aggregates and generic storage retain their custody and refusal rules. Floating values do not gain structural key or ordering admission. Arithmetic permits quiet NaN payload choice at the producing instruction; bit transport does not. Native arithmetic entries additionally admit the thread's rounding/subnormal/exception controls before effects and restore controls after trusted foreign calls on both returns. The C ABI continues to transport words and borrowed word/byte views; no floating or owning-Rust value crosses it.

The changed Core meaning and admission affect VC-001, VC-003, VC-007, VC-013 and VC-016. Existing well-typed source keeps its behavior; `f32` and `f64` become reserved type names, so conflicting user declarations must be renamed. Surface's bounded-integer/Bool syntax, scalar-0 lowering and current scalar/returned-Result callable word ABI are unchanged by the Core floating extension. Floating Surface syntax, inference and connectors remain pending. Stable VC/SF/RP identifiers and the SSH example are retained.

Historical counterexample: the frozen `4a1b8c3` native runtime has a pending-x87 admission defect. With a preexisting unmasked x87 exception, Clang18 can emit a waiting instruction during control inspection and trap before the intended refusal; the earlier empty-state environment test did not exercise this state. The `f48c20ca7404696cc14e44456789ba74cd2b1ce2` correction checks x87 controls without a waiting instruction and masks pending exceptions before restoring foreign-call controls. Its physical regression accompanies this edition; selected overlay validation and the exact clean-build mapping remain separate records. Earlier selected passing outcomes remain valid observations of their original inputs, not coverage of this counterexample.

This interface review targets Core `f48c20ca7404696cc14e44456789ba74cd2b1ce2`, including the ordinary floating-value source from `4a1b8c3`, the separate `bc04bd8` word-width analysis and the six-file pending-x87 correction. Surface Result source and its retained reports are taken from canonical `29203fb2a41c28d49b8166a80324b22363a9a0ba`. The prior draft.9/contract8 review at `95efa0031abc7653704814b887aee0df2057ead1` and all saved conformance, source and performance records retain their original scope. Clean-build/export correspondence and selected IEEE checks are separate evidence; no earlier DefraDB product or proof is relabeled. `ScalarStep.bitOnly` is a one-step reference result; emitted C, ISA and floating-environment refinement remain trusted boundaries. The new experimental owning-Rust prototype and isolated stable-permutation API are outside this source review.

The separate `bc04bd86e179163917c8ac291be6be898eed679a` word-width analysis narrows selected shifts under proven actual-history facts while preserving 64-bit word semantics and all outcomes. It changes no public source, ABI or Surface contract. The `c2cdbd787d031bdcd1f1f0461ccd36625a343ea0` Number fixture uses ordinary bool-returning exports; its selected component checks are not stored-database execution or pending-x87 coverage. These earlier products retain their source pins; this document composition does not turn them into tests of the corrective compiler.

## 0.1-draft.9 - contract revision 8

The separate private review at `95efa0031abc7653704814b887aee0df2057ead1` also used draft.9/contract8 for `T:ord` and declaration-order field selection for `ref.cmp`. That source is included in this Core review: comparison can borrow a priority while its payload remains unsettled, while structural hashing and equality still require `K:key`. This retained private history is not a second authenticated canonical draft.9 release. Surface has no corresponding ordering declaration or connector.

Surface adds direct `Result[A,B]` returns for scalar payload contracts. Both `Ok` and `Err` are ordinary returns; a dynamic payload/input violation still traps. Callable exports publish a tag and payload only on ordinary return. Existing scalar source/API fingerprints and single-result ABI remain compatible. Selected API retrieval includes both payload contracts. Result calls/locals/parameters, general sums, matching, propagation, resources and standalone Result execution remain unsupported.

VC-003 gains this bounded connector, using existing Core named-word output admission and `runHostObserved`. Core implementation and instruction semantics do not change; its reviewed source revision stays fixed. The independent 131-input corpus was committed before implementation and is replayed through both lowering strategies, reference execution and Clang/GCC O0/O2/sanitizers. This adds no compiler theorem, production ABI freeze or token/deployment win. Other VC/SF/RP mappings and the SSH example are preserved.

## 0.1-draft.8 - contract revision 7

VC-013 corrects a stale exclusion of word spans from the typed C entry. Live read-only `span` inputs have been supported since `400976be`; the paired text now records their pointer/count transport, lifetime, alignment and alias obligations. No compiler, ABI or contract revision changes. Surface scalar-0 remains word-only and its richer host connector stays unimplemented. Existing word-span host and entry-span fixture evidence retains its original source revisions; this editorial correction does not claim a new native proof or performance result.

Core libraries may declare finite byte-layout sets. A packed-byte map can bind one or two parameters, expand the selected tags in a procedure name and emit concrete checked maps. Existing individual maps keep their original behavior. The added source admission affects VC-001, VC-012, VC-014 and VC-016. The example imports the standard library’s 16-bit little/big-endian set and runs all four input/output combinations. Duplicate tags are rejected. Surface scalar-0 and its callable ABI remain compatible.

## 0.1-draft.7 - contract revision 6

Core removes the typed-storage instruction `compact.finish`. Import the [compaction library](../../core/std/compaction.vive) and use `call compact_finish<T> cur vec -> done failed` to finish any live cursor. Code that already knows its live regions are contiguous can use `compact.close vec cur -> done retry`. A refusal leaves the cursor live and the output vacant. The checked library moves unread owners into holes and preserves their order, the backing allocation and its capacity.

This changes Core source admission under VC-003, VC-004, VC-007 and VC-016. The existing VC-005 loan rule applies to close. Surface scalar-0 emits none of these instructions. Its source, lowering and callable ABI retain their previous meaning. Broader Surface storage and resource connectors remain pending.

Generic compaction analyses now justify selected read, keep and exhausted-close
checks on actual Reference histories. Their closed control-flow tables include
both outcomes and loop backedges; unknown writes and calls discard observations.
The library separates its initial close from the exhausted close and continues
to move one element at a time. The native emitter retains ordinary typed value
assignments. Core syntax, refusal, fault, custody and ABI contracts are unchanged,
including VC-003, VC-004, VC-007 and VC-016. Surface scalar-0 uses none of these
operations and its lowering remains compatible. This is an internal optimization,
with no new Surface capability, paired contract revision or performance claim.

## 0.1-draft.6 - contract revision 5

The allocator observation boundary now preserves the returned pointer's identity while retaining real allocation requests and refusals. This is an internal native change, with unchanged Core/Surface semantics and ABI. Focused optimized/LTO, sanitizer and real allocation-limit checks are separate from the retained full conformance run; no new vector speedup is claimed.

The ordinary vector library now removes an element by taking the tail and carrying it backward through checked exchanges. Generic exchange/swap lowering transfers scalar record and descriptor fields individually, avoiding a large temporary aggregate. It preserves all original bounds guards and does not recognize or replace an algorithm. Wrapped deque growth moves the shorter ring segment into newly reserved slots using ordinary checked transfers; separate array-model lemmas establish the two resulting ring orders. The general fixed-byte-field optimization uses a proved refusal prefix while preserving original body checks and caller-visible effects. These internal changes preserve Core source meaning, ABI and Surface contracts; the paired edition and contract revision are unchanged. Native performance evidence remains separate from the model proofs.

Correction: the earlier vector and sparse helper removals relocated algorithms
into compiler-generated C. They did not meet the native-Vive implementation
goal. Packed-byte maps also bypassed their checked bodies. All three now use
ordinary instruction lowering. Historical source reviews and timings below
retain their original scope and are not acceptance of the corrected compiler.
This backend correction leaves the accepted syntax and Surface contract intact.

Core removes the `slots.reserve_gap` opcode. Import `std/sparse_gap.vive` and replace `slots.reserve_gap cells count cut` with `call reserve_gap<T> cells count cut`. The ordinary checked procedure validates the cut, reserves before moving any resident, and moves the suffix in descending order. The source is now compiled by the ordinary instruction emitter. The earlier complete-procedure C replacement and dense-vector bulk replacement have been removed, as has the separate C packed-map emitter. Allocation, storage layout and the C compiler remain trusted native boundaries.

The pair also corrects documentation of existing borrowed reference/slice results with `@parent`, immutable `ref.hash`/`ref.eq`, and the `PackedBytes` query procedures. These library results borrow their collection and cannot escape through the typed C export. Surface scalar syntax and lowering do not use the removed opcode and remain compatible; richer Surface storage and borrowed-result connectors remain pending. VC/SF/RP identifiers and the SSH example are unchanged. Historical conformance and timing records retain their original source revisions.

## 0.1-draft.5 - contract revision 4

Core removes the `buffer.insert` and `buffer.remove` primitives and their C runtime helpers. Ordered insertion and removal now compose the ordinary checked transfers in `std/owned_vector.vive`. Import that module and replace `buffer.insert vec i item` with `call vector_insert_reserved<T> vec i item`, or use `vector_insert<T>` when growth is desired. Replace `buffer.remove vec i item` with `call vector_remove<T> vec i item`. Call actuals must be distinct slots; copy an index word when it also supplies the inserted value. The public vector procedures preserve order, resource custody and refusal behavior.

This narrows accepted Core source and therefore advances the paired edition and contract revision. Surface syntax, scalar lowering and shared outcome/loan obligations are unchanged: the scalar connector emits none of the removed operations. The independent array model remains a specification, separate from execution of the Vive library. Native checks exercise the library's original-pointer, refused-growth and active-loan behavior.

The integrated reference also records sparse `slots.reserve_gap` growth used by the wrapped deque. It retains resident order and resource custody while adding vacant storage; its allocator and native boundaries remain separate from the reference-model proof. The already-published Surface private-inference changes remain in draft.4 below.

Optional Surface `emit-core-export --calls shared` now uses existing typed Core procedures. Inline remains the default after mixed native size results and unchanged complete test executables. Both paired references document argument copying, error propagation and budgets. Source semantics, ABI, edition and contract revision are unchanged. Independent callable evidence covers 393 cases with both modes; the separate sharing probe records source sizes, native text and executable sizes without claiming a deployment win.

## 0.1-draft.4 - contract revision 3

Surface adds optional private scalar parameter annotations under bounded monomorphic inference. Public parameters and all scalar results remain explicit; conflicting callers, unresolved parameters and ambiguous conversion contexts reject. Conversion constraints resolve after call/body constraints so declaration order does not choose a type. Existing explicitly typed source retains its meaning. The grammar change is additive; Core admission, callable ABI and the 20 shared runtime contracts remain unchanged, so contract revision 3 is retained.

The scalar API command can select a public function and its closed numeric-domain dependencies. It preserves a canonical contract fingerprint and validates the whole source. This reduces returned context without claiming incremental compilation or whole-agent savings. Independent standalone/native and callable Rust tests cover the expanded inference corpus. The six-task source probe remains development evidence, below the minimum 2x floor; it is not a language-efficiency acceptance result.

## 0.1-draft.3 - contract revision 3

Core source admission now rejects two explicit states of one frame that select the same live fields, including reordered fields and unused declarations. This narrows previously accepted source, so the paired edition and contract revision advance. Migration requires removing a redundant structural alias or using an admitted nominal resource family for distinct protocol phases. One explicit full/empty alias, implicit layouts and raw cleanup remain legal; the rule does not enforce terminal actions or dynamic instance identity. Surface grammar and implemented connectors are unchanged, and all VC/SF/RP identifiers remain.

The former `same-shape-protocol-gap` fixture is superseded by `duplicate-frame-state-layout`, an exact-diagnostic negative using the original library. `structural-frame-cleanup` is a positive control that performs raw cleanup, reacquires a value and calls an implicit-full finalizer without a transition; its saved marker must be 73. Historical accepted runs remain evidence for their recorded revisions. The separate `051e391` nominal equality/admission proofs retain their original scope.

The `81a08fc` review adds typed `owner.grow` and `slots.reserve` under the existing reserve/outcome/loan contract. Old values and sparse occupancy survive growth, added cells are zero or vacant, and refusal retains storage. Existing source behavior, public ABI and Surface syntax/connector coverage are unchanged, so the edition and contract remain draft.3/3. The shared gate includes the committed 27-case relocation/refusal/active-loan suite. The `3241bcf` fork-outcome study is separately linked: its exact-state recovery result and two-bit native prototype introduce no production fork instruction or ABI.

The `c603729` call-window feature, merged with growth at `638a6b4`, adds temporary `view[offset,count]` byte actuals. Bounds preflight precedes transfer; a shared refusal edge must admit both preflight and callee refusal states. Parent permissions, complete descriptor restoration on normal return, and full-parent host admission remain explicit. This additive syntax does not change prior calls, the C ABI or Surface syntax/connector status; draft.3/contract3 remains. The shared gate exercises the reference window/PNG driver and guarded native sanitizer/rejection suite.

## 0.1-draft.2 - contract revision 2

The Core target now documents typed word and byte views, explicit resources and recursive disposal requirements, scoped read references, indexed moves, structural ordering, stable sorting by a key with an independent payload, and bounded pure-word native tabulation. Typed hexadecimal operands and additive exit lists remain separate from the ordinary System grammar. The byte-view C entry has explicit interval admission, partial-write and host-lifetime boundaries; typed references do not cross that ABI.

Surface grammar and semantic contracts are unchanged. Its host-target description identifies the separate Core C route, while automatic Surface lowering remains unimplemented. All VC/SF/RP identifiers and the SSH worked example are retained. A sealed library receipt does not close the generic same-shape protocol gap. Native and library optimizations retain their own proof and measurement boundaries.

Source review records now use Git revisions and reviewed file paths instead of custom source hashes. The spec and browser runners no longer hash source or assets. Generated-document parity, grammar/link checks and functional fixtures remain. Historical measurement reports retain their original provenance; no old run is represented as a new conformance run.

The subsequent `86c2fde` review adds the implemented synchronous `mutbytes`-to-`bytes` call admission to VC-005. Repeated actuals require exclusively read-only formals; normal success or refusal restores the caller's original access without a backing copy. The existing shared-read/exclusive-edit contract, host ABI and Surface grammar are unchanged, so edition and contract revision remain the same. The independent replay covers eight Rust-owned buffer cases with Clang and GCC (16 native calls), including refusal, prior writes, result canaries and post-return access. The shared conformance manifest includes accepted read reborrowing and rejected mixed reader/writer aliasing.

The `9dcc5f5` review documents the bounded shrinking-window analysis and its reference-interpreter theorem in VC-016. Source, grammar, outcomes, ABI and Surface obligations are unchanged, so no companion semantic change or contract revision is needed. Independent source/emission mapping carries 7,320 native and 80 reference invalidation observations to that commit; those checks are distinct from the earlier full spec conformance run and from performance measurements.

The `b4877e0` Core review adds literal-table and packed-byte map declarations plus checked `divmod`. Tables preserve their input on an out-of-range lookup; maps distinguish preflight refusal from a completed output prefix; division reads both inputs before either destination changes. These are additive Core profile forms under the existing outcome, loan and backend contracts. Existing source meaning and the host ABI are unchanged. Surface grammar and automatic lowering remain unchanged and pending. The expanded conformance run at that revision passes all 19 fixtures, 23 bounded sum inputs, two native storage programs and four Rust-host inputs. Fresh Chromium checks cover both generated references in both themes at four viewport widths, plus reader, keyboard, clipboard, motion, print, no-JavaScript and local-file flows. Earlier reports remain in Git history.

The `20ea3c0` review documents multiple named C word results, captured and in-place byte maps, and `u24le`/`u24be`. C output pointers follow formal declaration order and are published together only on success; byte writes retain their existing partial-write policy. Maps copy the original captured word for each element and preserve an unprocessed element on refusal or fault. Existing single-result signatures and source forms retain their meaning, so the shared outcome/loan contract and edition remain unchanged. Surface's target description is updated without adding Surface syntax or claiming a connector. The conformance cases exercise captured 24-bit maps and the existing named-output reference/native suite.

The `893b6bc` review adds private host-authorized synchronous word-only foreign leaves, packed byte reads and explicit-width sign extension/arithmetic shifts. It also records the `90b92d2` common-limit fallback placement. Existing operations and shared outcome/loan contracts retain their meaning, so the edition and contract revision remain unchanged. Surface's target descriptions are updated; its grammar, numeric semantics and automatic connector remain unchanged and unimplemented. Conformance reuses the packed-read and signed-word suites and adds declaring-module admission, C object compilation and reference-rejection controls. Foreign provider behavior remains separately validated.

The `8b17054` review adds packed byte writes with complete-field and unsigned-value preflight, retaining earlier writes if a later operation refuses. The shared element encoder and public little-endian byte-I/O helpers preserve their existing outcomes. Conformance now exercises the packed-write reference/native suite. The second frozen authoring pilot is recorded as development evidence, without a Surface implementation or whole-task token claim. Existing contracts and the paired edition remain unchanged.

The canonical `0aef7a7` scalar connector is reconciled with the newer Core target and contract revision 2. Core implementation and the existing Core fixtures are preserved. Source-map metadata and integration records use source paths and Git revisions instead of source or binary hashes.

Clarify that non-chaining applies within each comparison precedence level; grouping makes nested comparisons explicit. The executable scalar parser enforces this grouping requirement.

Implemented the scalar-0 development profile: a Python Surface parser/domain checker, bounded acyclic lowering into generated System Core source, independent source/oracle checks and full-flow Core/reference/native tests. Source semantics are unchanged; the new edition records implemented subset coverage, limits, development commands and evidence. Broader S0 remains a candidate.

Both references now identify the scalar connector and its private terminal trap transport, bound-input standalone entry and observed native output. Core implementation files and the reviewed source inventory are unchanged by the connector; the review revision advances from `8b17054` to `22ab1d4` to include the additive resource library. Model/native proof boundaries and the general protocol phase/instance gap remain intact. Independent mathematical/literal oracles, source edits and isolated lowering mutations guard against self-confirming tests. No token-efficiency or production binary-size gain is claimed.

The shared checker requires passing scalar integration evidence with Git provenance; CI runs source rejections and actual Surface → Core admission/reference → native `-O0`/`-O2`. Missing tools or stages cannot pass. Runtime semantics and the 20 shared VC contracts retain revision 2; this is a new documented implementation profile, not a breaking language change.


The `f9e378b` Core change adds a final standalone `?` to fallible typed-storage instructions. It elaborates to the existing checked ordinary error return, preserving source-local ownership diagnostics, fault behavior and the requirement for a success successor. The paired references distinguish this form from candidate Surface `Result` propagation and required scope cleanup; scalar-0 syntax is unchanged. Existing outcome and custody contracts retain revision 2. The shared conformance harness includes the committed propagation fixture and its independent native allocation/disposal and rejected-exit checks.

The `7124ab6` Surface change adds `emit-core-export`, which lowers the existing scalar-0 language to Core's direct-word callable entry. Runtime inputs preserve domain guards, and scalar traps return false without publishing the result. Both references and VC-013 now identify this bounded connector; resources, borrowed host views and traversal remain pending. Core's implementation, host ABI, contract revision 2 and the Surface source grammar are unchanged. The callable test is included in the existing Core/Surface CI job.

The `6ca1966` Core refactor shares exit occupancy between checking and emission and proves which initially vacant formal indices are written, in declaration order without duplicate indices. The emitter uses that list; provider initialization and physical pointer aliasing remain outside the proof. Existing source behavior, host ABI, Surface connector coverage and contract revision 2 are unchanged. The mixed true/false provider fixture is included in shared native conformance.

The `2d2beff` review records private checked-fallback word copies and the shared per-exit write-footprint proof. Selected live words retain their exact reference-machine value and occupancy; passed call arguments and unknown operations stay by reference. Public signatures, source semantics, refusal and cleanup obligations, Surface connector coverage and contract revision 2 are unchanged. Conformance adds the caller-observing interleave fixture; native refinement and performance remain separate.

The `051e391` review adds exact recursive type-equality and named-argument admission proofs, with the resolver slot-list premise and exactly one actual occurrence. The pending-read library uses two phantom `ReadJob` phases. Existing typed admission behavior, family-wide disposal, native ABI, Surface connector coverage and contract revision 2 are unchanged. Matching and mismatched nested-phase fixtures exercise the public checker; the separate ordinary System frame gap remains observed.

## 0.1-draft.1 - contract revision 1

Initial paired Surface S0 and Core C0 reference, reviewed against published Core `890b83c3fca094e27f3a068ed9e2498235c3391a`.

- Surface S0 supplies a concrete candidate grammar: keyword-free function declarations, `:=` bindings, explicit boundary access, domain contracts, compositional results, resource scopes and structured tasks/traversal. These are review/authoring candidates, not a production syntax freeze or an implemented frontend.
- Core C0 documents ordinary System/linked resources, the separate typed-storage source route, public read-only Rust-host export and the traversal Plan API without merging their value universes or proof boundaries.
- Twenty shared VC rules connect meaning, outcomes, custody, validity, effects, concurrency, host admission and compiler/runtime obligations. All 42 retained features and 24 resource profiles remain mapped; the full SSH worked example is preserved.
- Generated HTML editions share the approved Yuzu identity, navigation, local search, theme controls, code copying, printable layout, diagrams and a conceptual GIF with a static alternative.
- Static parity/source-drift checks and public Core conformance fixtures make future updates reviewable. The numeric counterpart is hand-authored, not generated by Surface. Automatic source-to-Core connectors, the half-token authoring result and full application parity remain pending.

Compatibility impact: this edition introduces documentation and acceptance fixtures. It does not change Core semantics, its implementation, the root numeric frontend or public CLI routing. Earlier syntax research remains available as controls; S0 does not silently replace it in an executable.

Interface review at `53a13955a1a7b807971545ec61e10f88496dbc81`: Reviewed derived checked key procedures and template invalidation, allocator-refusal preservation, and the generic same-shape protocol phase/instance source gap at 53a1395; both specs retain their distinct implementation/proof limits.

Interface review at `491013d565a2f0d0748383d7e9bf9839ec1ea008`: Reviewed the only Core interface delta since 37b7edc: 86c2fde synchronous readonly byte reborrows in Check, Native and ByteRanges, with independent admission/source review and 16 Rust-host calls. Surface lowering remains pending; earlier full conformance and browser reports retain their original revision.

Interface review at `0c0cdc66b5924646aefc5bfbabba20766f7b03c0`: Reviewed 9dcc5f5 shrinking-window selection, invalidation and original-interpreter load theorem, with independent final-source/emission mapping for 7320 native and 80 reference observations. Added its four proof modules to the source inventory. Semantics, Surface lowering and ABI remain unchanged; performance and full spec conformance retain separate evidence.

Interface review at `b4877e0aa9ad4ccb40dd8fea65523ec38ac84eb2`: Reviewed b4877e0 additive literal-table, packed-byte map and divmod syntax, admission, reference behavior and native boundaries. Added their three implementation modules to the source inventory. Existing Surface grammar and lowering remain unchanged; independent runtime checks are recorded separately.

Owner clarification after `d3a8741`: 2x token efficiency against idiomatic direct Core is the minimum acceptance gate, with continued improvement beyond it and failure-inclusive task accounting. Updated Surface VC-019 and SF-042, the active plan and agent context. Core VC-019 was reviewed: its checking/runtime rules remain compatible and unchanged; this is an evaluation-policy clarification, not new language behavior, a measured result or a connector. Edition and contract revision are unchanged.

Interface review at `be7b505fd931064fb41bbf931c401ee5309db69f`: Reviewed the 423cbc8 conditional byte-call loan theorem, positional resolver connection and unchanged admission behavior. Added ByteCalls to the source inventory. Type substitution, execution restoration, host provenance and native refinement retain separate evidence; Surface lowering and the paired contract revision remain unchanged.

Interface review at `20ea3c0f0de6dcbbef9d59783f8d16520565b515`: Reviewed 20ea3c0 named C output ordering and transactional publication, captured/in-place byte maps and exact three-byte layouts. Existing source forms and shared outcome/loan contracts are preserved; Surface syntax and automatic lowering remain unchanged.

Interface review at `4026d0cb3227ce8b2f9342dbdb1a0f324e0b8fb7`: Reviewed 4026d0c bounded word-range selection, ordered call restoration, conditional reference load/store theorems and outlined checked fallback. Added four proof/analysis source paths. No source syntax, host ABI or Surface semantic change; native rendering and pointer validity remain separate.

Interface review at `893b6bce08020fab51b496c7eb940a475c671154`: Reviewed 893b6bc host-authorized foreign leaves and origin-only export theorem, 90e packed reads and explicit signed widths, and 90b common-limit fallback placement. Existing System and shared outcome/loan contracts remain unchanged; Surface syntax and automatic lowering remain pending.

Interface review at `8b17054568884c59327fb4783a243229bf1a2937`: Reviewed 8b17054 packed-write full-field/value preflight, unchanged map prefix and host publication rules, and the public byte-I/O substitutions. Added the frozen PNG authoring pilot as development evidence. Existing contracts and Surface grammar/lowering status remain unchanged.

Interface review at `22ab1d4e7fcbca6657689faf010846a3a2f2398c`: Reconciled scalar-0 with Core 22ab1d4: retained packed reads/writes, signed words and host-authorized foreign boundaries; reviewed the additive pending-read library without changing the host ABI.

Interface review at `1aba5507d04a2a4c6fb9ecc942bb5b6199386a90`: Reviewed f9e378b ordinary refusal expansion and ownership/source-location checks; System grammar, runtime IR, native ABI and candidate Surface Result cleanup remain unchanged.

Interface review at `2f0c2e781b2e74c36832da5cae25713644d934a9`: Reviewed6ca1966 shared exit occupancy and proved foreign write indices; original formal positions/order, provider initialization, physical aliasing and Surface connector boundaries remain distinct.

Interface review at `f290abc1ce047d1541a5772fc5ab05ec6c35dcdc`: Reviewed 2d2beff shared per-exit write footprints and immutable-word private fallback selection; exact reference slot value/occupancy, caller-visible effects, public ABI and native-renderer boundaries remain distinct.

Interface review at `051e391b4098a276e6cff090e777c8c8b8c4e9ea`: Reviewed 051e391 recursive nominal equality, resolver-list correspondence and exact-one named argument theorem; typed phantom phases, family-wide disposal, provider behavior and the ordinary System frame gap remain distinct.

Interface review at `6cfe1c8ec2e8cc26e7b5e790e1710c023db8292e`: Reviewed 6cfe1c8 duplicate explicit frame-layout admission and its exact Nodup theorem; implicit layouts, structural cleanup, typed nominal resources and general lifecycle duties remain distinct.

Interface review at `81a08fc8ff42e8685a3df69457408d98a47f12b6`: Reviewed 81a08fc typed owner/sparse growth preservation, no-op/refusal and active-loan admission; mapped 3241bcf fork-outcome study separately from production behavior and ABI.

Interface review at `e175bca5e48054faf07884c15918b841f8dfd3d3`: Reviewed checked call-scoped byte windows at 638a6b4, preserved with growth and paired notes in e175bca; bounds/parent-loan proofs, preflight/refusal agreement, descriptor restoration and unchanged host ABI retain separate native/foreign limits.

Interface review at `73121b07bbf2f9758f909da1c0c7fe2ca1d6281c`: Reviewed named private-field read grants and call-site bounds specialization through 73121b0: per-hop visibility and loan limits, interpreter-prefix and arity premises, window invalidation and unchanged public ABI remain explicit; native and model evidence stay separate. The additive Core field modifier and internal optimization preserve draft.3/contract3; Surface syntax and richer connectors remain unchanged. Added resident-key and call-bounds fixture/suite coverage.

Editorial study link: the later `JoinPlan` prototype at `08ad40e` is described separately from the recorded `73121b0` production interface. Its common-world, ordinary-return premises and open fault/progress/C-refinement boundaries do not change the paired contract or the retained conformance checkpoint.

Interface review at `11856142f2e19ec2d7a5d629bc727082545fe40a` joins the accepted `31769c3` reverse-map source and the separately scoped `08ad40e` JoinPlan study. Separate-output maps may visit source elements in reverse order while writing forward; element byte order, captured-word copying, whole-range preflight, completed-prefix effects and existing alias rules are explicit. The mirrored-index theorem has bounds premises and is distinct from reference/native replay. The mandatory conformance suite adds the reverse-map fixture, reference checks, source rejections and native/portable-endian sanitizer runs. Surface syntax and its scalar connector are unchanged; draft.3/contract3 is retained. The reviewed source inventory now includes the study and its open-heap emitter without treating the study as production fork syntax.

Interface review at `6ce35bb5c2fc510c49438710ac50897a11f8e7c4`: Reviewed 6ce35bb5 removal of buffer insert/remove primitives in favor of ordinary Vive vector procedures, exact adjacent-element loop recognition and guarded native bulk movement. Existing outcome, ownership, loan and host ABI obligations remain; Surface scalar syntax and lowering are unchanged. Full focused and paired conformance run recorded separately.

Interface review at `3461392f658eb9c13a073c65d6c3a49db9bb3f07`: Reviewed the combined vector-library migration, retained slots.reserve_gap admission and resident-order semantics, and Surface private inference. The source merge preserves both histories; vector opcode removal advances the pair to draft.5 / contract 4. Focused and full conformance results are recorded separately.

Interface review at `6b277ab05bb84193172d09226f59c34032da5198`: Reviewed shared `slots.len`, `slots.capacity` and `slots.has` admission and deque/list resident reads from `a46290d`, composed with the vector/reserve-gap changes. Observations retain the existing read-loan and mutation rules. Surface scalar syntax, lowering and the shared contracts are unchanged, so draft.5 / contract 4 is retained. The source record advances to the final merge; existing conformance and timing reports retain their original measured revisions.

Interface review at `9cb3d395b4194e9e315d4c346cbbea9584df09b9`: Reviewed ordinary sparse-gap library and exact complete-procedure recognition after removal of its dedicated C runtime helper; generated bulk movement preserves the checked reserve/refusal and resident-custody behavior. Reviewed collection-rooted reference/slice result admission, immutable key reads and PackedBytes byte-query libraries with unchanged Surface scalar lowering. Native correspondence and performance evidence remain separately scoped.

Interface review at `fc13a806f2e139e56b1dc24483f4a70fee47eedb`: Removed dense-vector and sparse-gap algorithm replacement and whole-map C emission; all now compile checked source bodies through ordinary lowering. Renamed primitive byte IO module, retained general analyses, and documented remaining native runtime algorithms explicitly. Historical C-substitution performance does not establish current performance; Surface scalar syntax and contracts are unchanged.

Interface review at `fc5d5d5307b5efda65744ae73528238c06740a34`: Reviewed generic field-wise exchange lowering and ordinary vector/deque source, including complete descriptor custody and unchanged bounds guards; reviewed general BytePrefix refusal proofs. Core and Surface syntax, ABI and contract revision remain unchanged.

Interface review at `fcd03b2592fad1efa7be52eaed414321a0296f8d`: Reviewed allocation-result input-only assembly against the prior boundary, preserving pointer identity and observable requests/refusals. Independent Clang/GCC O2/O3/LTO, sanitizer and real-libc memory-limit checks pass; Core/Surface semantics and ABI are unchanged. Prior full conformance remains attributed to its recorded source.

Interface review at `bd01da5f38a3a80228766e9cd4baabfb79b5a61e`: Reviewed the typed-storage close and custodied failure edges introduced in 5b452f9, the ordinary library and sequence proof updated in ee5b2b1, and the multi-export driver introduced in d802ce3. Surface scalar-0 and its ABI remain compatible.

Interface review at `941042fba85e33f7236c38ab817157e5b30e6892`: Reviewed 941042fb generic cursor bounds/vacancy/exhausted-close certificates on actual Reference histories, ordinary Native transfers and checked compaction control flow. Source admission, custody/refusal contracts, ABI and Surface scalar lowering remain unchanged; C rendering and performance retain separate validation.

Interface review at `0ff5c79f729af36cb0b3a3c0942aafb8c26d537e`: Reviewed the finite layout-set parser and mapper expansion at e7c2ebc4, the standard endian sets and their ordinary map elaboration. Paired source pin 0ff5c79f includes the previously reviewed cursor certificates and changes no reviewed implementation file relative to 941042fb. This additive Core grammar preserves existing map outcomes, the callable ABI and Surface scalar lowering.

Interface review at `f48c20ca7404696cc14e44456789ba74cd2b1ce2`: Paired Core f48c20ca source review: explicit ordinary f32/f64, one-step reference limits, corrected no-wait x87 admission/foreign-return restoration, borrowed ordering and bc04 word-width analysis. Surface Result text and retained evidence are preserved from canonical29203fb; prior 4a products and the pending-state counterexample keep their original scope.

Interface review at `09780e9c6eed3e48d77e61c908e5b72869180153`: Reviewed the combined typed-storage implementation at this Git revision. The ordinary generic cursor moves (eab7bf7/c74817e) and nonoverlapping literal byte-window check (adfb933) retain their scoped proofs and tests. The earlier f48 IEEE and 29203fb Surface Result evidence keep their original revisions. Existing resource-heap and hash-set library changes retain separate custody and timing evidence.

Interface review at `2b98052010ceaf22573f4709eefd0fded2b18b48`: Reviewed the merged emitter manifest, System and layout imports, shared word parsing and successor edges, Rust-host line diagnostics, and structural-hash pipeline. Surface grammar, custody contracts and host ABI remain unchanged; the pair keeps draft.11 / contract 10. Existing owner checks remain finite evidence, with no new native-refinement or application-performance claim.

The reviewed source layout keeps the fixed C generators under [`core/tools/emitters`](../../core/tools/emitters/HostMain.lean), the System implementation under [`Vive/System`](../../core/Vive/System/State.lean), the FIFO and host models under [`Vive/Channels`](../../core/Vive/Channels/Model.lean) and [`Vive/HostLanguage`](../../core/Vive/HostLanguage/Model.lean), and the original scalar suite at [`core/bench/kernels/RESULTS.md`](../../core/bench/kernels/RESULTS.md). These moves retain the existing source-interface inventory and shared contract revision.
