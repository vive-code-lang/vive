# Vive Surface

## Start here

Run these commands from the repository root:

```sh
./surface/vive check surface/spec/examples/sum.vive
./surface/vive api surface/spec/examples/sum.vive
./surface/vive api surface/tests/programs/scalars.vive --entry inferred_compose
./surface/vive run surface/spec/examples/sum.vive --entry sum_to --inputs '[20]'
./surface/vive build surface/spec/examples/sum.vive --entry sum_to --inputs '[20]' --output /tmp/vive-sum
/tmp/vive-sum
```

`run` and `build` require Core's pinned `lake build vive nativeC declarations`; native builds also need a system C compiler. The example returns 210. Inputs are bound during emission; the native executable prints Core observation JSON. Read the [profile limits](spec/SPEC.md#implemented-scalar-development-profile) before using other S0 examples.


**Surface** is Vive's higher-level source language and frontend layer, owned by Shahzad's team. **Core** is the lower-level language and systems layer under `core/`, owned by Jeff's team. These names are locked.

Surface work covers source syntax, parsing, names, elaboration/inference, diagnostics and lowering through an agreed Core interface. `parser` and `frontend` may describe compiler components; they are not alternative names for this top-level layer.

This directory holds the [Surface S0 specification](spec/SPEC.md), its [local HTML edition](spec/SPEC.html), the development compiler and decision record. The **scalar-0** profile checks and lowers a bounded scalar subset into Core and its native C path. One explicit read-only `Words` input also composes through whole-root helpers; see the [word-span guide](tests/libraries/word-spans/README.md). One explicit read-only `Bytes` input and call-local windows can flow through Source helpers and checked Core calls; see the [bounded byte guide](tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md) and [helper composition](tests/libraries/borrowed-bytes/helpers/README.md). The experimental opaque-owner connector adds explicit finalization, immediately matched owner transitions and modeled-trap cleanup. Broader S0, resource/concurrency integration and production syntax remain open. Root `./vive` is still the separate numeric research frontend.

The [counted four-owner profile](tests/resources/count-four/README.md) admits
standalone implicit one-family resource graphs with exact loop custody; explicit
instances and imported count helpers keep their narrower budgets. The separate
12-history full-flow gate passes 24 Reference/48 native observations and exact
physical events; no general lifecycle or performance claim follows.

The [marked count composition](tests/resources/count-four/scopes/README.md)
removes manual acquisition/error-join scaffolding with existing explicit policies.
Both compact Source forms admit checked Core and each pass their separate
26 Reference/52 native gate with exact physical events. Broader resource/ABI and whole-agent token guarantees remain open.

Pure public plain records now have a [callable word-leaf boundary](tests/records/native/README.md)
with explicit layout metadata and generated-header libraries. Its finite
Reference/pointer/value qualification and retained evidence pass.

Declared [signed and nonnegative domains](tests/numeric/signed/README.md) support
checked arithmetic, bitwise operations and shifts over the existing word carrier.
Signed [copyable records](tests/numeric/signed/records/README.md),
[outcomes](tests/numeric/signed/outcomes/README.md) and
[compound count-loop state](tests/numeric/signed/copyable-counts/README.md) have
separate finite Reference/native gates. Keep nominal types, intermediate failures,
snapshots, active payload bounds, padding and ordinary Err0 distinct from traps.
Opt-in [`--calls auto`](tests/build/auto-copyable/README.md) chooses existing
inline/shared lowering for pure copyable graphs; inline remains the default.
Broader resource/host profiles and whole-agent token gains remain open.

The bounded [mutable-byte connector](tests/libraries/mutable-bytes/README.md)
adds one explicit `edit input:Bytes` root, checked call-local windows and
[readonly reborrows](tests/libraries/byte-reborrows/README.md). Readonly calls
preserve the parent's edit capability and cross real checked frames/adapters;
prior writes survive ordinary refusal and later traps. Direct indexed stores on exact
edit roots are qualified separately in the [byte-store guide](tests/libraries/byte-stores/README.md).
General stored/escaping views and resource/host mixtures remain outside these
byte profiles.

The [native library builder](tests/build/library/README.md) exposes closed Source
scalar/outcome and readonly byte/word entries as Linux shared libraries with
Core-generated C headers and selected API metadata. Inputs remain runtime values;
`build-lib --entries NAME...` additionally packages one to eight Source-only
public exports in one library with per-entry generated headers/APIs; see
[native export groups](tests/build/library-group/README.md).
Optional [`--link-layout compact`](tests/build/compact-layout/README.md) selects
measured ELF packaging with default flags unchanged. Pure scalar-input
[record-bearing outcome producers](tests/records/native-outcomes/README.md)
also use the existing checked word carrier and generated headers. The separate
[pure copyable input profile](tests/records/native-outcome-inputs/README.md) admits
scalar/Bool, plain-record and copyable outcome inputs under checked word contracts.
`build-lib` preserves the existing standalone `build` command. The [frozen-provider extension](tests/build/library-provider/README.md) separately
admits explicit checked readonly Core providers. Provider-free plain records use
the qualified word-leaf path above. Owning/host/mutable library interfaces and
provider-native-record combinations remain outside these profiles.

Surface targets **at least 2x token efficiency versus equivalent direct Core authoring**, preserving guarantees and execution efficiency. The first six-task source probe misses this floor; whole-agent cost is unmeasured. Improvement must continue beyond the minimum. Routine instruction/cleanup/capture details should be inferred or lowered, with necessary boundary contracts kept explicit.

The experimental [private typed-unit connector](tests/operations/retire/README.md)
also accepts one incoming view-dependent duty and a checked consuming terminal.
It rejects paths that abandon that duty, then emits a private Core procedure.
This adds neither a host owning ABI nor general asynchronous cleanup.

Private [whole-operation forwarding](tests/operations/split/README.md#private-source-forwarding)
also derives a complete checked provider contract: `finish = core.target_first(value:0);`.
Both ordinary owning exits and exact view dependencies remain explicit in
authoring context. Bounded [private continuations](tests/operations/composition/ADMISSION.md)
now let that caller exchange and release returned backing while retaining the
late duty. Written exits must account for every live role; omitted exits forward
them unchanged. Bounded [nested operation continuations](spec/SPEC.md#s-owner-010)
compose checked provider calls with complete ordinary-exit contracts and named
word results. Stored products, general operation bodies
and owning host exports remain outside this profile.

Closed [copyable records](tests/records/README.md), field bindings and
[public Source record-outcome helpers](tests/records/outcomes/public/README.md)
compose through checked Core. Compound helper signatures stay Source-only;
scalar native wrappers retain their ABI. Resource/generic fields remain open.

The first [standard Source byte module](std/README.md) provides checked fill
and reverse operations, including existing call-local windows. Vendor its
ordinary source explicitly; no implicit package search is required.
[Source-only module graphs](tests/libraries/byte-module-dag/README.md) compose
byte/value libraries and shared domain leaves with complete dependency authority.


For runtime scalar arguments, emit a direct-word Core entry instead:

```sh
./surface/vive emit-core-export surface/spec/examples/sum.vive --entry sum_to --output /tmp/sum.vive
core/.lake/build/bin/nativeC export /tmp/sum.vive surface_export vive_sum_to > /tmp/sum.c
```

The resulting C function takes one `uint64_t` per parameter and a result pointer. True writes the typed result; false means a scalar trap and leaves the result untouched. A successful Bool false is true with result zero. The caller must supply a valid, aligned, writable result pointer. There is no copied input buffer or result sentinel. This emits no Rust wrapper and adds no resource support; see the [callable interface](CORE_INTERFACE.md#direct-runtime-scalar-export).

`python3 surface/tests/exports.py --artifacts /tmp/surface-exports --cc gcc` checks the independent scalar corpus and zero-argument exports through Core reference execution and a Rust caller. Use `--core /path/to/core` to select another built Core toolchain; `--core-revision REV` records a supplied revision without authenticating it. Git provenance is detected only at the actual project root. Missing tools fail the test.

Callable exports support `Ok`/`Err` returns with scalar payloads through `Result[A,B]`, including identical-contract forwarding, copyable Result locals and exhaustive `match` on a helper call or local. Scalar entries may match helpers too. Ordinary errors remain distinct from traps. Read the [result guide](tests/results/README.md) for examples and limits. Named outcomes now support nullary alternatives and up to three scalar payloads, including three independent ordinary error causes; see the [structured-outcome guide](tests/structured/README.md). Exact-error scalar `Result` propagation is implemented: `value := helper(args)?;` unwraps success or returns the original error from the containing function. See the [propagation guide](tests/propagation/README.md). Private helpers accept copyable Results and named outcomes, with independent parameter values and contextual constructors. Exact calls, typed locals and return contracts can infer private input annotations; see the [private outcome guide](tests/parameters/README.md) and [inference cases](tests/inference/outcomes/README.md). Explicit public copyable outcome inputs also compose across modules and callable exports; see the [public outcome guide](tests/public-outcomes/README.md). Core-library outcome inputs, nested/general resource payloads and automatic ordinary resource cleanup remain pending.

The bounded [scalar pattern-binding trial](tests/pattern-bindings/CONTRACT.md)
adds `Ok(n) := helper() else { return Err(0); }` for explicit early-exit policy
without a dummy initializer. The selected scalar names enter the enclosing block.
It excludes owning/VariantCall alternatives and composition with `using` failure
scopes. The finite scalar Reference/native and Source refusal gates pass.
Separate provider checks and the
[six-arm ordering experiment](tests/host-ordering/algorithm/ablation/README.md)
exercise bindings alongside module reuse. Complete paired source costs still
exceed the compact Core control; observable call counts, broader tool edits and
whole-agent gates remain open. Try [the small example](spec/examples/pattern-bindings.vive).

Closed private [scalar records](tests/records/README.md) support nominal products,
read-only fields, independent local copies/assignment and explicit private helper
snapshots. They lower to word slots without a sum tag or heap object; public
entries retain scalar transport. Record imports/owned fields/public record ABI
remain outside this development slice.

Private [consuming helpers](tests/resources/take-helpers/README.md) use
`finish(take owner:Numbers,...)` to factor complete drain/finalize policies.
They consume one ordinary input on success/error and settle modeled traps;
argument evaluation finishes before transfer. Existing `edit` helpers retain
their input. The [module-only extension](tests/resources/module-take/README.md) exposes
consuming policies under closed public Source contracts; native owner transport
remains excluded.

Private owner transitions can consume a live resource and return a held resource on either ordinary exit. Match it immediately and handle its terminal duty explicitly; see the [transition guide](tests/transitions/outcomes/README.md). A refused call can also bind its retained input to a fresh arm name; see the [retained-input guide](tests/transitions/retained/README.md). Owning outcomes are not copyable helper values or public parameters.

Bounded modules share domains and scalar/copyable-outcome helpers with qualified imports,
closed public contracts and canonical nominal identities. Try
`./surface/vive check surface/tests/modules/fixtures/entry.vive`; read
[the module guide](tests/modules/README.md) and [S-MODULE-001](spec/SPEC.md#s-module-001).
Body edits and context retrieval track every imported source. Named sums retain
closed public payload contracts. [Private resource modules](tests/modules/resources/README.md)
may use one explicit checked Core provider behind public value wrappers.
[Opaque resource interfaces](tests/collections/opaque/README.md) now admit
module-only acquisition/edit/take operations with defining-module-only Core
bindings and finite Reference/native qualification. Resource-bearing host
entries, imported owner transitions and generic imports remain unsupported.
The [counted-helper composition](tests/collections/counted/modules/README.md)
permits `for i in 0..count` inside defining-module retained-`edit` helpers for one
opaque resource family/provider; callers reuse those helpers across modules.
The root-only editor has no provider argument and fails closed for resource graphs.
Pure graphs also support [static forwarding declarations](spec/SPEC.md#s-module-004):
`pub run = policy.combine(success:0);` keeps the imported target's unbound names,
order and nominal contracts. Named literals are checked; no runtime closure is
created. Private resource/provider graphs support the same closed value forwarding with one explicit checked provider; owner inputs remain excluded.

Inspect an existing checked Core library with `./surface/vive core-api FILE --lake /path/to/pinned/lake`. Add `--within` for the entry module's lexical view. This preserves Core's visibility, typed formals, both ordinary-exit occupancies and returned-loan sources; it does not add Surface imports or cleanup. See the [query guide](tests/interfaces/README.md).

For several callable modules, add `--export-name NAME` to `emit-core-export`.
Named shared helpers stay private; source APIs and the default `surface_export`
remain unchanged. See the [composition guide](tests/named-exports/README.md).

The experimental `--core-library FILE` bridge binds private explicit scalar
`Result` or named `Ok`/`Err` declarations to checked public Core word procedures.
Named alternatives carry zero to three scalar fields with exact per-exit arity.
Input snapshots, active-domain guards, ordinary refusal/Fault distinctions and
native publication remain explicit. Use `emit-core-export` with `--output`;
the separate [read-only byte connector](tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md) adds one synchronous input and checked windows. Richer host/resource profiles remain separate.
[Contract and independent qualification](tests/libraries/multi-output/admission/CANDIDATE.md)

```sh
./surface/vive check surface/tests/libraries/multi-output/program.vive \
  --core-library surface/tests/libraries/multi-output/provider.vive \
  --core-query compiled
```

The first [opaque-owner slice](tests/resources/owned/README.md) binds an existing Core resource, matches acquisition, and checks explicit `edit`/`take` calls. Ordinary finalization and error policy stay in source; modeled Surface traps run the selected finalizer once. It is tested through Core/reference/native execution. Anchored loans, Core/native faults, cancellation and general resource scopes remain outside this connector.

The [isolated failure-scope experiment](tests/resources/failure-scope/README.md)
qualifies explicit keep/replace failure cleanup through actual Core/native and
scripted Reference execution. Its broader experiment remains distinct from the
[qualified bounded normal cleanup loops](tests/resources/failure-scope/loops/admission/README.md); see the
[admission review](tests/resources/failure-scope/ADMISSION.md) and
[complete cost limits](tests/resources/failure-scope/COSTS.md).

Private Surface helpers may accept one explicit `edit` owner, retaining it on
ordinary and modeled-trap exits while the caller selects finalization. See the
[helper guide](tests/resources/helpers/README.md) for the bounded contract and
full-flow tests. This adds composition, not a measured token reduction. Retained
owners can also cross checked loop conditions, back edges, `break` and `continue`;
see the [real-file loop corpus](tests/resources/loops/README.md).

| Document | Purpose |
| --- | --- |
| [Language specification](spec/SPEC.md) | Candidate grammar, full rule reference and shared Core compatibility contracts |
| [Paired-spec maintenance](../docs/spec/README.md) | How both references, generated HTML, source review and conformance stay aligned |
| [Plan](PLAN.md) | Goals, architecture, implementation order and acceptance gates |
| [Decisions](DECISIONS.md) | Settled choices, candidate mechanisms and open questions |
| [Core interface](CORE_INTERFACE.md) | Current checked target, bring-up commands and ownership boundary |
| [Research map](RESEARCH.md) | Original brief, requirements, findings and measured evidence |
| [Token target](TOKENS.md) | Matched-source and whole-task measurement, fair baselines and bloat review |
| [Recovered features](FEATURES.md) | Feature-by-feature preservation, evidence, limits and acceptance |
| [Resource protocols](RESOURCES.md) | Shared checking model and 24 resource profiles, including SSH |
| [Syntax lessons](SYNTAX.md) | Surface candidates recovered from the earlier design |
| [Authoring and deployment experiments](../docs/research/agent-authoring-and-deployment.md) | Prior art, compact decision edits and contract-aware code sharing to evaluate |
| [Checked body edits](EDITING.md) | Experimental source-revision validation, atomic publication and independent tests |
| [Shared scalar calls](CALL_SHARING.md) | Optional procedure sharing, native evidence and unchanged default |
| [Checkpoint](PROGRESS.json) | Machine-readable implementation status and next milestone |
| [Testing](TESTING.md) | Independent oracles and required Surface-to-Core-to-native integration |
| [Resume development](STATE.md) | Crash recovery and durable checkpoint procedure |

The [first executable checkpoint](PLAN.md#first-executable-checkpoint) has scalar behavior and real Core/native integration evidence. The separate [bounded host connector](tests/host-ordering/README.md) qualifies explicit whole inputs through runtime, editor/provider freshness, product preservation and mutation controls. The [Source-owned ordering policy](tests/host-ordering/algorithm/ablation/README.md) also passes independent behavior controls; its complete token comparison remains negative. Richer values, broader resource/concurrency and scoped traversal remain open. Production syntax and numeric defaults remain subject to the agent authoring experiments.

Private [checked projection groups](tests/projection-catalog/README.md) now reuse
physical getter signatures from fresh Core metadata while retaining explicit
Source domains, outcomes and payload guards. The group and exact-prototype forms
pass the frozen 13-history Reference/native replay; two separate frozen public
tool histories pass stale-provider and unreachable-import refusals. Broader
signature shapes, editor/context qualification and cost measurement stay separate.

Private scalar helpers can infer parameter contracts. Ordinary public declarations stay explicit; static forwarding reuses one imported closed contract. The [six-task source probe](authoring/README.md) measures the current syntax against handwritten Core; it remains below the required minimum and does not measure whole-agent cost.

The earlier research remains in `docs/vive/`; this directory consolidates the active Surface plan without replacing its evidence or moving the numeric prototype. Read documents on demand rather than loading the entire research corpus into every agent task.

Follow the repository `AGENTS.md` and [coordination protocol](../docs/agent-coordination.md). Coordinate interface decisions with the Core team and preserve its active work.

The experimental [ordinary owner profile](tests/resources/stack-four/README.md) now
admits four nested synchronous opaque acquisitions, explicit inner-before-outer finalization,
and checked cleanup on modeled Surface traps. Independent tests retain ordinary
error causes, physical handle identity and close order. Borrowed dependencies,
cancellation and arbitrary native/provider faults remain separate work.
