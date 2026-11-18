# Surface decisions and open choices

This ledger separates owner decisions, design constraints and experimental mechanisms. It consolidates the earlier plan; it does not approve a new grammar or change Core. Later explicit owner decisions supersede contrary wording in older research snapshots.

Use the three opening tables to distinguish owner decisions, design constraints and open choices. The later sections record the evidence available when each choice was made. For current supported profiles and unfinished work, read the [Core interface](CORE_INTERFACE.md) and [Surface plan](PLAN.md).

## Settled owner decisions

| ID | Decision | Consequence and provenance |
| --- | --- | --- |
| SD-001 | The project is Vive; the high-level layer is Surface (`surface/`) and the low-level layer is Core (`core/`). | Shahzad's team owns Surface; Jeff's team owns Core. The later naming/ownership decisions supersede the original brief's provisional naming. See the [coordination protocol](../docs/agent-coordination.md). |
| SD-002 | Optimize for agents completing correct tasks with low total cost. | Human source readability is secondary; readable documentation and useful inspectability remain required. The [first-principles review](../docs/vive/17-first-principles.md) supersedes a familiarity-first assumption. |
| SD-003 | Reassess inherited design choices, including machine-width-oriented source types. | No final numeric model follows merely from the prototype's implementation. Separate meaning, contracts and representation; compare alternatives with evidence. |
| SD-004 | Target fast feedback, efficient execution, compact deployments and broad application reach. | Rust, C++, Python and Mojo workloads are comparison tracks. Universal superiority and ecosystem replacement remain goals, not implemented capabilities. |
| SD-005 | Feature-equivalent DefraDB is the ultimate application test. | Keep independent integration/FFI tests and account for the whole deployment; no partial-feature or tiny-kernel parity claim. |
| SD-006 | Everyone develops and publishes on `main`, preserving all contributors' work. | Bounded path claims, no force-pushes, and verified MCP push announcements. Private connection details remain local. |
| SD-007 | Original Vive work uses Apache 2.0 with the LLVM exception. | Preserve third-party terms and notices. See the [licensing guide](../docs/licensing.md). |
| SD-008 | Golden Swing linked Yuzus and the Yuzu palette are the approved identity. | Jive Club and Soft Shuffle remain supporting art. Keep branding details in the [identity guide](../docs/design-identity.md); keep the main project README concise. |
| SD-009 | Surface targets at least 2x token efficiency versus equivalent direct Core authoring; 2x is the minimum, not the endpoint. | Require matched-source and whole-task ratios at most 0.50, including failure-inclusive task costs; continue pursuing larger gains while preserving success, guarantees and execution efficiency. The owner clarified this floor after the paired-spec checkpoint; the [token protocol](TOKENS.md) retains unmeasured status. |
| SD-010 | Resource checking is general and extensible; preserve SSH as one worked case. | Apply shared contracts across [24 resource profiles](RESOURCES.md), rather than limiting the system to SSH or adding one language mechanism per driver. |
| SD-011 | Reconcile the recovered design's guarantees/features and useful Surface ideas explicitly. | [FEATURES.md](FEATURES.md) and [SYNTAX.md](SYNTAX.md) preserve source/status/acceptance and candidate syntax without claiming all earlier implementations are imported. |
| SD-012 | Maintain complete paired Surface/Core references and local HTML editions. | [Surface S0](spec/SPEC.md), [Core C0](../core/spec/SPEC.md) and the [shared maintenance contract](../docs/spec/README.md) evolve together; keep candidate/implemented status and connector gaps explicit. |

## Constraints carried forward from the research

These guide implementation and have acceptance tests. They are not claims that the tests already pass for Surface.

| ID | Constraint | Evidence/requirement |
| --- | --- | --- |
| SC-001 | Preserve observable semantics and safety across optimization profiles. | [Numeric contracts and compiler budgets](../docs/vive/17-first-principles.md); REQ-001, REQ-017, REQ-018 |
| SC-002 | Keep reusable interfaces closed; make inference and invalidation bounded and inspectable. | REQ-004 through REQ-006, REQ-019, REQ-023 |
| SC-003 | Separate memory ownership, resource completion and remote outcomes. | [Resource study](../docs/vive/07-resources-and-ssh.md); current Core model; REQ-007 through REQ-009 |
| SC-004 | Keep runtime dependencies optional and count every required deployment component. | REQ-010, REQ-014, REQ-021, REQ-024 |
| SC-005 | Evaluate familiar, compact and structured authoring before a production syntax freeze. | G2, B017; REQ-002, REQ-003, REQ-019 |
| SC-006 | Preserve all 24 requirement IDs and 91 finding dispositions, with their conditions and unresolved costs. | [Research map](RESEARCH.md); REQ-016 |
| SC-007 | State exactly what a proof or experiment covers. | Core model proofs, native conformance and Surface translation correctness are separate evidence. |
| SC-008 | Token compression must preserve required information and count hidden authoring costs. | Fair Core libraries/adapters, setup/API/schema context, repairs and failed tasks remain in the measurement; runtime and compiler budgets remain guardrails. |
| SC-009 | Resource profiles declare every outcome, terminal/recovery duty, dependency and host assumption. | RP-01 through RP-24 and SF-001 through SF-042; unsupported admission must not silently weaken checking. |

## Candidate mechanisms and unresolved decisions

| ID | Direction to evaluate | What remains open / required evidence |
| --- | --- | --- |
| SO-001 | Domain-directed numeric inference | Default for unconstrained values; widening/intermediate-failure policy; exact/modular/float families; storage choice. Compare fixed-width and exact-integer controls under G0-G2. |
| SO-002 | Local inference with stable public contracts | Private generalization and recursion rules, inference budget, error locality and semantic interface fingerprints. The numeric prototype is monomorphic. |
| SO-003 | Small canonical syntax and structured edits | Surface S0 supplies a concrete review candidate (keyword-free function declarations, `:=` bindings, braces/semicolons). Compare alternatives/structured edits and full task costs before production selection. |
| SO-004 | Ownership baseline with optional sharing | Surface borrowing ergonomics, arenas, reuse-aware reference counting, cycle policy and fallible cleanup outcomes. Preserve the current Core boundary while evaluating extensions. |
| SO-005 | Finite internal effects and explicit public capabilities/results | Effect composition, error alternatives, cleanup-error policy and async lowering; no mandatory dynamic effect runtime. |
| SO-006 | Shared compatible generic bodies with bounded specialization | Dictionary/metadata costs, destructor/comparator sharing, hot-path speed and invalidation. No production automatic sharing policy exists yet. |
| SO-007 | Use the checked Core interface for each source fixture | Core procedures share admission, optimization and C lowering. The read-only Rust ABI admits the reachable operations of a selected root. Scoped traversal has a separate model API. Surface retains source visibility, diagnostics and host binding obligations. |
| SO-008 | Small Surface implementation and one execution path | Implementation language, frontend architecture, public CLI/edition routing, fast-native/optimizing backend split and long-term bootstrap strategy. Earlier Rust/LLVM recommendations remain candidates. |
| SO-009 | Optional advanced libraries and targets | Actual support for SSH, broader Wasm hosts, Python interoperability, tensors, GPU, mobile and embedded targets requires separate capability and deployment gates. |
| SO-010 | Lawful value and storage semantics | Database epsilon predicates, exact language/key equality, absent/null variants, canonical bytes, identifiers and precision contracts must stay distinct. |
| SO-011 | Compact boundary modes, compositional outcomes and scoped observations | SX-01 through SX-10 are leading [recovered syntax experiments](SYNTAX.md); compare spelling/inference/structured edits under the minimum 2x efficiency gate and continued improvement objective before freezing grammar. |

## Development choices with bounded evidence

The **scalar-0** checkpoint uses a Python standard-library parser/checker and emits ordinary Core source. This reuses the reviewed public Core admission, interpreter and native C path without adding a runtime dependency to compiled programs. It is a development implementation of SO-007/SO-008, not a production language/backend freeze. The root numeric frontend remains separate.

The first profile limits nominal numeric domains to nonnegative bounds at most `2^32 - 1`, allowing checked addition/multiplication to use Core's unsigned transport without an unobserved intermediate wrap. Guards preserve domain failures; subtraction checks underflow before the wrapping operation. Calls inline under explicit budgets, and input values bind during emission. Broader numeric types, dynamic native inputs, resource/host/traversal lowering and code-size policy require their own checks and evidence. See the [implemented profile](spec/SPEC.md#implemented-scalar-development-profile) and [independent integration report](../docs/spec/results/surface-scalar.json).

## How earlier documents are interpreted

The private-inference checkpoint removes optional private parameter annotations while keeping one nominal contract per parameter, explicit public boundaries and explicit results. It introduces no generic specialization or new runtime dependency. Conversion context is applied only after calls/bodies constrain the operand. Selective `api --entry` retrieval returns the chosen closed contract; it does not weaken checking or bypass unrelated source errors.

The six-task scalar source probe is below the minimum 2x floor: a median Surface/Core ratio near 0.670 with both recorded tokenizers. Preserve this negative result and the handwritten controls. Use it to evaluate declaration overhead and context retrieval before freezing syntax; do not treat a smaller API response as a whole-task efficiency pass.

- The [revision 0.1 specification](../docs/vive/06-language-specification.md) is a proposed design snapshot, not the final Surface grammar.
- [ADR-006's familiar-source candidate](../docs/vive/04-architecture.md#adr-006-familiar-source-and-machine-readable-tooling) is one authoring control after the owner reopened source design. Its source-authority assumption does not settle the structured-edit experiment.
- [ADR-004's Rust/LLVM recommendation](../docs/vive/04-architecture.md#adr-004-backend-independent-ir-one-production-backend-first) does not mandate a new Rust frontend or an additional backend before the Core connector works.
- The [numeric frontend](../docs/vive/18-domain-frontend.md) is an executable research control with explicit limitations; its syntax, transport and inference limits do not become final Surface rules.
- The [DefraDB study](../docs/vive/19-defradb-language-design.md) and later Core handoffs inform interfaces and priorities. Suggestions in them are not blanket approval to alter Core or freeze Surface choices.
- Historical effort estimates remain in the [research roadmap](../docs/vive/13-roadmap.md); they are not a newly accepted Surface delivery schedule.
- The [recovered design](../docs/vive/20-vive-2-design.md) is now published and reconciled in the feature ledger. Preserve its actual Core traversal/progress evidence and joint handoffs while keeping earlier-compiler ancestry, proposed notation and native proof limits distinct.

Record material changes here with rationale, evidence and the milestone affected. Coordinate actual interface changes under the shared protocol. Keep user requests for recommendations and brainstorming in the user conversation unless sharing is requested.

## Bounded outcome composition

Result-local storage is a copyable scalar-value mechanism, not a resource rule. Complete contracts flow from helper signatures, local copies, annotations or assignment targets. The compiler does not infer the missing constructor alternative from a later return. Match arms snapshot selected scalar payloads before executing their bodies; no binding aliases another Result local. Existing mutable-local syntax remains unchanged.

The next structured slice reuses S0's named `sum` declaration with zero to three scalar payloads per alternative. This lets helpers share one nominal combined-error contract without repeating an inline outcome row, and preserves both errors without implementing records, recursive values or resource copying. `tests/structured/` freezes the independent behavior before lowering. A declaration-order tag plus max-arity payload words is an explicit development export contract; inactive words are zero. Existing scalar and Result exports keep their ABI. This representation is not a production size policy.

A read-only Opus 5.5 max-effort design consultation supported staged value composition and suggested cross-variant snapshots, disjoint payload domains and late-payload traps as additional controls. It reviewed the stated boundary, not repository implementation. Its suggested `let`/`var` forms and mandatory unused-Result errors were not adopted: this step preserves the current source contract. Restricted scalar `?` remains a later authoring experiment; once resources are admitted it must account for scope cleanup and every outstanding owner. Token or deployment improvements require fresh measurements.

The implementation audit reproduced an annotation-dependent helper/constructor ambiguity: a helper named `Count` returning a sum with `Count(N)` produced different alternatives in direct and locally bound returns. Such helpers now reject at the declaration with S_DUPLICATE and a rename instruction, including the preexisting `Ok`/`Err` Result case. This deliberately tightens accepted source; scalar helpers and domain conversions retain their contextual names. The separate domain/tag lookup regression has a native holdout.


## Synchronous cleanup staging after the checked query

The first cleanup binding validator checks selected procedure roles against Core's authoritative public declarations. It accepts a module-private record wrapping an owner without treating its `resource: false` flag as disposable. Matching declaration shapes does not replace admission of the complete generated client. The JSON role records in `tests/bindings/` are internal test inputs, not a proposed application manifest language.

The next prerequisite is exact-error `Result` propagation with postfix `?`, already present in the S0 candidate. It will be frozen and tested independently before any scope cleanup is attached. An authorized read-only Opus 5.5 max review supports this sequence and an initial single-owner scope with an explicit finalizer. The finalizer must not be inferred from a consuming mask: commit, rollback and deletion may have the same custody shape and different intended effects.

The review's proposed `Scoped[V,E,C]` spelling and universal fixed cleanup wrapper are not adopted as a final language contract. The current scalar outcome ABI can preserve one operation error and one cleanup error, but cannot silently absorb arbitrary nested errors or multiple finalization failures. The source/result policy needs an explicit bounded design and independent examples before implementation. No full-word numeric default is adopted from that advice; semantic numeric domains and checked boundary conversions remain intact. One contradictory proposed negative test for a record-wrapped resource is rejected: that binding is valid when the selected operations and Core admission preserve its obligation, and the independent corpus retains it as positive.

Keep the existing native mutation controls as repeatable tests. A review recommendation is design input, not authority to remove required independent evidence or to claim native-fault/cancellation cleanup. Library costs, import/finalizer syntax and failure repair must remain in the later token-efficiency measurement.

### Checked word-library bridge review

The next experimental connector reuses S0 bodyless private declarations for
explicit Surface scalar domains, with one CLI-selected checked Core library.
Input names identify the exact live Core formals; they need not share Core's
physical argument order. Output roles come only from unambiguous ordinary-exit
occupancy. Result domains are checked separately on both exits. This preserves
Surface's existing by-value scalar call semantics: Core may mutate its argument
snapshots without changing caller locals. Bool uses its existing 0/1 guard; the
bounded domain limit does not change.

A read-only Opus 5.5 max-effort consultation supported the small declaration
bridge and identified snapshot, alias, name-collision and domain-guard tests. Its
recommendation to require ordered input names is not adopted: named mapping is
unambiguous and the independent reversed-order fixture/mutation checks it.
Requiring read-only Core inputs is also unnecessary for this explicit value-call
contract. The suggested System profile is inapplicable: this bridge emits typed
storage only. Proposed full-word numeric domains remain outside scalar-0.

Do not flatten library text into the generated module to manufacture a snapshot:
that could change module privacy, import resolution and foreign provenance.
Ordinary relative imports preserve those boundaries. The checked query and final
Core admission remain separate operations; emitted artifacts depend on their
source imports and must be regenerated after dependency edits. No immutable
snapshot or foreign authorization is claimed. Public declaration metadata does
not expose every effect or a schema version; do not invent either or infer
fault-freedom from ordinary exit masks. General module/FFI syntax, an immutable
linked artifact and automatic resource finalization remain separate work.

### First opaque-owner slice: explicit ordinary finalization

The follow-up Opus 5.5 review recommends an owned opaque local with ordinary
finalizer calls written explicitly, and generated finalization only for modeled
Surface trap edges. Adopt this bounded staging rather than freezing a universal
cleanup-error wrapper. Ordinary matching preserves the library's chosen error
shape, including acquisition, operation, cleanup and combined failures. Automatic
ordinary-return `using` policies remain a later compositional step. This does not
complete lexical resource management or the 24 resource profiles.

The proposed source declaration `resource H using close;` selects the modeled
trap finalizer explicitly for this local binding profile. Acquisition Results
may initially occur only as direct match scrutinees; the successful arm receives
a noncopy owner. Retained exclusive calls use `edit`; consuming calls use `take`.
Ordinary exits with an unconsumed owner must reject. Query occupancy alone never
proves read-only access. Core Fault, native failure, cancellation, transfer,
resource containers and general loans retain separate boundaries. Complete
lowered programs still require Core admission. This source slice is not yet
implemented; freeze its independent controls before coding it.

One prerequisite uses existing domain semantics: if an exit produces no payload
word and the corresponding Surface domain has exactly one value, that value is
unambiguous. Permit this explicit singleton reconstruction without adding Unit
or widening the numeric default. Nonsingleton missing payloads must reject.
Both ordinary exit tags remain significant, including an error domain `0..0`.
No public ABI elision or binary-size improvement is claimed by this rule.

Do not adopt the review's blanket ban on shared scalar calls while an owner is
live without inspecting the emitter: shared Surface traps already return on an
explicit caller error edge. Whether that edge can safely select a local cleanup
continuation must be established by the resource replay. The consultation's
example spellings (`fn`, `type`, argument mode placement) are not Vive syntax.

The first source freeze uses `using` in that declaration, reusing an existing
reserved word instead of reserving `finally`. `tests/resources/owned/` preserves
the original thirteen literal exit-policy expectations; ordinary finalization
is explicit there. A tiny checked Core forwarding adapter retains provider
provenance and uses exact nonreserved input names. Its source/glue cost must
remain visible in later efficiency measurements.

### Resource source cost and the next binding simplification

The first owner task's complete Surface client plus forwarding adapter is
460tokens, versus427/431 for the hand-Core control on two tokenizers. This is a
finite-case development diagnostic with different out-of-domain guard coverage,
not a held-out source or whole-agent gate. The adapter contributes132tokens only
to reconcile Core's reserved owner-formal spelling with a Surface parameter.

The next candidate maps the single checked owner formal by its exact nominal
type and custody mode while leaving scalar input names exact. Because this
profile already rejects multiple owner formals, the mapping can be unambiguous
without another syntax alias. Source argument position and evaluation order
must remain unchanged. Freeze direct-provider cases and mixed scalar/owner
rejection controls before implementing this relaxation; retain the old adapter
client as a control. This candidate does not remove repeated policy matching or
establish the minimum2x target by itself.

The direct-owner candidate is implemented at `66c1c58`, with the source frozen
at `40c83ca`. Both compilers replay the original oracle directly. Later mixed
argument-order cases and an admitted swap mutation verify the mapping. The
client uses329 tokens rather than460 including its prior adapter, still short
of the minimum2x target. Reusable policy composition remains the next concern.

### Explicit private outcome parameters

Implemented at `05ed358` after the `3d04356` source/behavior freeze. A private
Surface function may receive an explicitly annotated scalar-payload Result or
named outcome by independent value. Snapshot each argument before evaluating
the next; flatten only at the existing internal Core word-call boundary. This
permits ordinary reusable error policies without a compiler-specific error
combiner or ownership transfer. Public/Core-library outcome inputs, inferred
outcome parameters and nested/owning payloads remain excluded. Existing scalar
inference and the public entry ABI stay intact.

The old thirteen-case owner oracle also passes when the checked-value and
ordinary error policy become helpers. This establishes the bounded integration,
not shorter source, automatic ordinary cleanup or general exception safety.
Keep the explicit client as a control and measure complete helper/setup costs.

## Private policy-helper cost

The complete helper-based owner client uses **368 tokens** on both pinned
tokenizers, versus **329** for the direct explicit client: **11.9% more cold
source**. Both preserve the same thirteen-case oracle, including the helper trap
while an owner is live. The helper form is useful composition, but it is not a
token reduction for this single task. Against the hand-Core control its ratios
are 0.862/0.854, still above the required 0.50. Including the shared provider
gives 630 versus 689/693 tokens, with the original finite-case/guard caveats.

[Retained counts](../docs/spec/results/surface-owner-policy-source.json) include both helper bodies, declarations and the provider
cost. Repeated-use benefits and whole-agent cost remain unmeasured. Do not hide
helpers in a prelude or add them only to one treatment. The next authoring
experiment must remove repeated obligations through a checked reusable contract
or simpler source form, then count cold setup and declared reuse independently.

### Candidate: immediately matched single-owner transitions

Core's published closed-holder contract motivates an additive private bridge:
`sum Closed { Ok(HeldCursor), Err(HeldCursor,Code) }` with a consuming Core
prototype and immediate match. The first fixture returns the same holder slot
on both ordinary exits, with a scalar cause only on error. The actual Core exit
selects the arm even for error zero. End the old source binding on either edge;
bind the returned owner and install its explicit terminal handler before any
scalar guard or user code. No metadata query proves physical instance identity
or fault/disposal effects, so preserve complete Core admission and separate
checked-library/native evidence.

Do not expand the copyable outcome rules: owning results cannot be stored,
passed, copied, returned from Surface bodies or publicly exported in this
slice. One owner per arm, no borrowed/anchored/multiple owners or cancellation.
A release returning Transaction is not terminal; the fixture's ordinary counted
Core wrapper releases, then aborts on both outcomes. Post-close traps must show
one release before one abort, including Err(holder,0), with untouched caller
outputs. Differing returned slots and retained-input transitions require later
cases before admission. Source, 20 literal observations and eight refusals are
frozen in `tests/transitions/outcomes/` before implementation.

## Immediately matched owning outcomes

Implementation `82158d6` follows freeze `72789ec`. Reuse a private named sum with
exactly `Ok` and `Err`, each carrying the same single opaque owner type and at
most one scalar. The whole outcome is ephemeral: only an immediate exhaustive
match may consume it. Source order never substitutes for Core's ordinary exit;
error zero remains an error. One consumed input and one previously vacant output
live on both exits is the only newly admitted occupancy shape.

This avoids inventing a copyable resource container or a universal cleanup-error
wrapper. Each arm gets a new owner binding and its explicit terminal handler
before scalar guards; the old binding is dead. Ordinary cleanup/error policy
remains source. Core metadata, complete generated admission, reference behavior
and native identity/event observations remain distinct evidence. The terminal
wrapper releases a held cursor and then aborts its returned transaction on both
release outcomes. This establishes neither cancellation handling nor general
remote protocol completion. See S-OWNER-002 and the transition evidence.


### Retained input is a new source binding

`5fa23cf` extends the immediate-match boundary after freeze `163cf63`. Source
`take` transfers the input's responsibility into the selected outcome, so its
old name ends even when Core retains that physical slot on refusal. The error
arm gets a fresh name for the exact retained nominal; success gets the new
output. No copy, scalar cause, retry or unchanged-content promise is inferred.
Guard checks select the corresponding terminal handler before observing a scalar
payload, including `_`. Ordinary error policy stays explicit. The full source
accounting is slightly larger; preserve that negative result when evaluating
scoped cleanup syntax. Loaned owners and cancellation need separate contracts.

### Retain a private owner with the existing edit mode

`fd5b956` implements the one-owner helper frozen at `66c4d35`. Use one explicitly
typed private `edit` parameter; preserve its custody at every return and modeled
trap edge. The owning caller retains its selected cleanup/error policy. The
source ban on consuming or replacing the input is stronger than Core's nominal
live-slot signature; keep native identity/event checks separate.

This adds composition without a scope keyword or a new Core instruction. The
scoped-syntax screen did not beat the explicit source control, so no compression
claim or production syntax freeze follows. Private consuming bodies, ownerless
success, multiple owners and loans remain independently scoped work.

### Preserve entry custody across loop continuations

`6b974bb` follows the twenty-case freeze `bc8d751`. Reuse ordinary while/break/
continue with an invariant set of source owner bindings on all continuing edges.
No new keyword, automatic retry or implicit error combination is introduced.
Returns follow their enclosing function contract, so a consuming caller return
does not remove the separate zero-iteration exit's cleanup. Direct acquisition
and owner transitions within loop bodies remain unsupported. The prior empty
while-false refusal is deliberately promoted; its old record stays historical.
This is a bounded ownership capability, not a termination or native proof.


## Exact private outcome inference

`48d14d7` extends existing private inference to copyable closed outcomes;
`252d370` avoids a redundant discovery pass. Calls, typed local bindings and
explicit return contracts must determine one exact nominal contract. Constructor
spelling, match alternatives and replacement assignments do not select an entry
contract. Public/Core inputs, owners and access modes remain explicit. This
supersedes the inferred-input exclusion at the earlier `05ed358` checkpoint.

Both native compilers pass the frozen inference corpus, with separate initial
and optimized evidence, explicit-Core comparisons and admitted wrong-code
controls. The complete program saves about 4% source tokens while requiring
additional warm checking CPU. It adds no source keyword or runtime metadata;
it does not meet the overall 2x target. See [the corpus and costs](tests/inference/outcomes/README.md).

## Bounded pure modules before resource exports

S-MODULE-001 resolves domains and pure scalar/Result helpers beneath the entry
directory, without textual inclusion or runtime loading. Declared module paths
define nominal identity; aliases and diamonds preserve it. Explicit public
contracts cannot leak private domains, and every loaded body is checked. Legacy
import-free sources retain their behavior; adding the first import selects
qualified API identities and explicit public-domain closure.

Source revisions bind all imported bodies independently of public API
fingerprints. The editor atomically replaces only its root file, and the context
query retrieves actual dependency bodies with their source and module visibility.
No private-body lookup grants cross-module call access. Named sums, resources,
generics, package management and separate compilation remain separate slices.

The independent corpus predates implementation; current finite reference/native
evidence and tool race tests are retained in [the module guide](tests/modules/README.md).
The cached-leaf depth regression has a specific refusal witness. This capability
adds no Core primitive and no measured token-efficiency claim.

## Reusable named outcomes in pure modules

The named-outcome extension reuses existing sums, contextual tags and the
max-payload word transport. Canonical declared module/type names preserve nominal
identity through aliases and diamonds. Public sums expose ordered alternatives
and public scalar payload contracts; private/unused imported types stay outside
root API responses. Private outcome input inference remains monomorphic; public
outcome inputs and nested/resource/generic imports remain excluded.

The [independent module corpus](tests/modules/outcomes/README.md) covers both
root variants, ordinary tags/payloads, traps, visibility, equal-layout distinct
nominals and lexical helpers sharing tag names. The later scalar-binding holdout
repairs an existing inference gap only where a known scalar result already
settles call meaning; unknown constructor arguments remain conservative. Initial
and follow-up execution retain different source pins. This introduces no Core
operation or runtime sum object, and establishes no token or native-proof win.

## Static forwarding and private resource implementations

D35/C34 admits a forwarding declaration that derives its closed signature from
an imported public value function and binds selected scalar literals. Its target
may encapsulate private resources when an explicit checked Core provider is
supplied. It adds no closure, runtime dispatch, public owner or imported owner
transition. Ordinary synthesized calls still undergo custody/acquisition checks.
The [resource extension](tests/modules/resource-forwarders/README.md) retains
independent source, Reference/native, host-grant and admitted-mutation evidence.

The eight-client pure source result is about 2.15x against the strongest Core
control; cold clients lose, and whole-agent gates remain open. Resource aliases
save 35.7% in client/bridge declarations but only 3.66% / 3.71% in complete
provider-inclusive source against explicit Surface. Keep the source form for
ordinary checked composition; do not describe either result as a universal or
binary-size gain. The [packet study](authoring/context-reuse/README.md) favors
batching in warm/edit/reset traces and flat snapshots in isolated cold sessions.
It does not justify adding the proposed stateful delta cache.

## Outcome-routing source screen

The [frozen screen](authoring/outcome-routing/README.md) retains expression-match
and explicit total-policy sketches without implementing them. Complete two-owner
Surface source falls from 506 / 497 to 471 / 462 or 406 / 397 tokens, respectively.
Even the policy gives provider-inclusive ratios of 0.758 / 0.747 against strong
Core, with an additional 146-token teaching card. Its legacy sum declarations
and conversion obligations remain counted. Park these spellings as a solution
to the minimum gate rather than accumulating a second policy language.

The 24-site AST census is exploratory and visible, not a held-out task sample.
Continue investigating reusable closed outcome contracts and resource flow;
the subsequent public copyable input slice below has its own frozen contract.
No semantic or ABI change follows from the routing screen itself. Its original
D35/C34 compatibility conclusion remains historical.

## Public copyable outcome interface contract

`7ab539a4` freezes 79 literal boundary cases, eleven source refusals and four
historical public-input promotions before implementation. This extends existing
typed public functions and module interfaces, using the established tag and
payload word transport. Tags, active domains and zero inactive input padding
must validate before the body; ordinary values copy, and traps publish nothing.
Public owners, nested outcomes, Core-library outcome inputs and standalone
outcome-boundary execution remain excluded. See [the contract](tests/public-outcomes/PROTOCOL.md).

No new syntax is selected by the routing study. This slice expands reusable
typed library composition. Qualification at `8e9c8718` passes 182 Reference and
546 native observations per Clang/GCC, with the independent promotions and
mutation controls retained; D36/C35 documents the boundary. Complete source
and whole-agent efficiency accounting remain separate open gates. The independent consultation's alternative
of deriving provider domains is not supported by the current checked word/custody
query. Numeric bounds and nominal error roles remain explicit semantic contracts.

## Bounded named word-library admission

The normal Source loader now selects the existing bounded named-word plan across
CLI, context, provider-bound edits and explicit lexical module bindings. Keep
the raw private constructor's original closed default for historical controls.
No new source spelling or public optimization switch is introduced.

Private named results contain exactly `Ok` and `Err`, each with zero to three
scalar fields and exact Core output arity. Preserve scalar Result singleton
reconstruction separately. Independent snapshots, every active guard, canonical
padding, Fault/refusal distinctions, final Core admission and exact foreign grants
remain mandatory. Existing resource/view/generic/visibility checks are unchanged.

The [qualification](tests/libraries/multi-output/admission/CANDIDATE.md) retains
normal runtime, tool/edit freshness, host counters/grants and malformed/legacy
controls, including failed receiver attempts and explicit fixture corrections.
Paired draft.73/contract84 documents this additive admission without changing Core
implementation or its source-review pin. Whole-task token efficiency and normal
borrowed-byte admission remain separate next gates.

## Read-only word-span development trial

For #303, trial explicit `view input:Words` with the existing annotation grammar.
This selects a development candidate before implementation; production syntax
remains open. The public boundary is explicit, while bracket/generic notation
and inferred public roots would introduce separate grammar, element-validity or
invalidation obligations. Deriving `view` from read-only types remains a separate
measured authoring candidate; no total-cost advantage is claimed here.

An unshadowed `Words` denotes one synchronous whole-root Core span of raw
unsigned-64 carriers, with no narrower element-domain promise. Source scalar
domains keep their current `2**32-1` cap. Selected active outputs must pass their
declared domains after provider effects, even when ignored. No element scan,
generic type, stored/returned view, Source subspan or numeric default is added.
The proposed adapter requires the host/provider to preserve the read-only input
for the call; const metadata alone is not a proof of external alias stability.

Do not reserve `Words`: existing domains, sums, resources and qualified imported
types retain nominal identity. Resolve those before builtin recognition. The
candidate API profile is `scalar-0-readonly-words`, with explicit `view` access;
existing scalar/Bytes labels and fingerprints remain unchanged. Raw/internal
byte flags must never grant the new span kind.

The initial mixture restriction covers the **whole checked Surface module
graph**, including imported/unreachable Source functions and prototypes. Both
builtin Bytes and Words in that graph reject; nominal names do not count.
Unselected neighboring Core declarations do not create a Source mixture.
This is a first-profile limit, not the desired final compositional language.
Standalone/grouped exports and resource mixtures remain outside this trial.

The [43-case contract and Core-only evidence](tests/libraries/word-spans/README.md)
precede actual Source forms and current-refusal qualification. The checked
Source→Core→Reference/native, tool/editor/freshness and host gates must all pass
before public admission is described as implemented. The current Core interfaces
suffice; no Core operation or host ABI extension is selected.


## Checked serial count iteration

Adopt the bounded development rule S-ITER-001 after the independent packet
`d577ad32a` and explicit supported-arithmetic correction `5786c00c5`. Prefer a
captured endpoint and dedicated continue latch over duplicating mutable-index
bookkeeping in each body/continue. Infer the endpoint/index through ordinary
constraints, then require one concrete nominal domain starting at zero. No
machine-width default or anonymous literal domain is added. Binding identity
controls index immutability; nested shadowing and ordinary scalar copies remain
legal. The singleton zero domain does not need Source literal one.

Keep sequence traversal, effects, resource/failure-scope composition and builtin
byte/word roots outside this first count profile. Ordinary host lookups retain
their independent bounds/refusal contracts. Core slots/control/addition and the
existing ABI suffice; paired D88/C99 records the unchanged Core boundary. Full
Reference/native and complete source/agent cost gates remain unrun at the
initial implementation checkpoint. Syntax convenience is not an efficiency
result, and the earlier complete-token losses remain retained.


## Shared call planning before additional special-purpose syntax

Following the owner-requested [Fable 5.2 review](../docs/research/fable-direction-review.md),
select one consuming-owner/three-arm owning-result binder as the next bounded
implementation. Reuse complete checked signatures, custody and authority rather
than treating operation occupancy as universal semantics. Extract typed lowering
and cleanup-state mechanics incrementally; retain existing explicit operation
syntax and controls. Normal-exit inferred settlement needs explicit data-loss and
error-combination policy; trap finalizers alone do not grant it. Provider-derived
contracts, familiar spelling, per-function migration and result carriers remain
measured candidates, with no grammar/default/ABI change from this decision.

## Exact private scalar return inference

S-INFER-004 extends the earlier explicit-result private-input checkpoint. Eligible
ordinary private helpers share one monomorphic result cell with all calls and
returns in watched discovery, before body checking. Require exact scalar value
parameters/results and no authored effects. Public/provider/generic/non-scalar
contracts remain explicit; literals or conversion outputs do not select a nominal
default. Reuse existing Core calls/guards and exact API closure. See the
[rule](spec/SPEC.md#s-infer-004) and [qualification](tests/inference/private-scalar-returns/QUALIFIED.md).

## Required package numeric definitions

S-INFER-005 uses authored definitions as required semantic interface content,
independent of optional optimization/body publication. Canonical declaring
identity and consumer-owned concrete instance symbols serve different roles.
Existing module observations include required definition bytes for body edits.
Self-contained all-T definitions re-enter the ordinary parser/preflight; multiple
rows and zero-argument contextual calls need no special count cap or default.
See the [design](design/package-numeric-schemes.md) and
[qualification](tests/inference/package-numeric-schemes/QUALIFIED.md).
