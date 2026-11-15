# Surface development plan

This is the active Surface plan consolidated from the original brief, later owner decisions, the first-principles review, numeric experiments and the current Core handoff. The scalar-0 development compiler implements the first bounded path; the broader language remains planned. [Decision status](DECISIONS.md), [research provenance](RESEARCH.md) and [machine-readable checkpoint](PROGRESS.json) accompany it.

## Current checkpoint and immediate priority

The current implementation and qualification status is maintained in
[STATE.md](STATE.md) and [PROGRESS.json](PROGRESS.json). The milestone notes below
retain their original scope; superseded next steps are historical, not new work.

- Native plain-record entries (#411) and signed scalar domains (#412) are
  qualified and their raw evidence is retained. Existing word transport stays.
- Signed multiplication, division/remainder and bitwise operations (#413,
  #415–416) are qualified and retained. Signed shifts (#417) pass their finite
  Source/Core/reference/native gate and verified release retention.
- Opt-in auto call planning (#414) is qualified and retained. It avoids bounded
  recursive expansion failures using the existing shared emitter. Inline remains
  the default. The measured auto bundle adds 789 metadata bytes versus shared;
  this is an admission capability, not a performance or whole-agent gain.

Signed copyable records (#418), outcomes (#419) and pure scalar count loops
(#420) now have separate finite Reference/native gates and verified raw retention.
Their owning guides retain exclusions and original/informed/reused distinctions.
#421 extends only opt-in automatic planning eligibility to already admitted
copyable graphs. Its selected Core/maps match the exact chosen emitters and its
finite public native-bundle gate is qualified/retained. #422 separately qualifies
copyable signed loop state. Default inline remains.

#423 now reuses lazy invocation-local structural inference indices, preserving
three rounds and exact contracts/API/Core/maps in both independent probes while
record-map construction falls from six to one. Targeted and finite native gates
pass; it makes no overall timing/memory claim. Jeff owns the broader scaling
implementation below. Root's next bounded implementation is #424 optional compact
ELF packaging, frozen at `82015fcd6`: preserve default flags/manifest, compare
complete bundles and actual dynamic interfaces across matched layout arms, and
retain the readonly-data executable-page tradeoff. Broader runtime/deployment
costs remain separate; no minimum token gate is inferred from file size.

#425's pure compound producers and #426's pure copyable compound inputs now
compose through the existing Core word carrier. The independent input packet
`84caea52e` precedes implementation `b5fe98a3f`. A separate merged-tool replay at
`1f4112d80` passes the same twelve histories through 24 Reference/48 pointer/48
value observations; seven selected APIs/fourteen explicit Core products remain
exact. The original old-tool run stays separate. Mixed resource/host/view
boundaries and standalone compound JSON remain outside this slice.

#427 now implements one-hop numeric/Bool and whole-subrecord field replacement
in pure copyable graphs, reducing whole-record reconstruction at source level.
The ten independent histories were frozen `37e3bfcfb`; later static/fault forecasts
are separate. Complete RHS snapshots/guards precede selected-interval writes.
Affected89methods pass normal/-O; the separately retained native gate passes20 Reference/40 pointer/40 value observations. No heap/place,
caller write-back, resource/provider/host/view or public custody-context authority
is implied. Source compactness is not a measured token/performance gain.

#428 composes copied field RHS with ordinary checked resource helpers. The
six-history packet `9a25be408` covers retained/taken owners, effects, snapshots and
before/after-effect traps. Complete RHS custody traversal is mandatory; using
scope expansion stays explicitly excluded. Source111normal/-O and four actual
Core admissions pass; the separately retained native gate passes12 Reference/24 pointer/24 value observations. Fields never acquire
resource/loan authority and no Core operation or ABI changes.

#429 now implements complete field-RHS propagation under existing normal using
keep/replace. Freeze `709c74258` precedes code; success continuations retain exact
root/field tokens, raw constructor restoration and final ordinary custody checks.
Source134normal/-O and four real Core admissions pass; the native3f82b0fd6 gate
passes12Reference/24pointer/24value and65expectedstatusesrunner/supervisor0.
Fresh fullSource2,057methods336.849seconds exits0, preserving the prior2050failure.
Vector finalizer-error precedence, allocator/nativefree counts and new publicfacts
are not established. The earlier2050Source diagnostic failures remain separate.

### Next S5 stage: private owned wrappers (SF-007)

The first [one-owner wrapper](design/owned-wrappers.md) Source slice is qualified
at `f4d13eec2`: local private owner-first products, guarded constructor transfer,
destructive unpack and delegated trap cleanup. Four independent Source histories
pass eight Reference/sixteen pointer/sixteen value-native observations; six static
actors and two admitted metadata-order fault products remain separate. The fresh
full Source suite passes 2,082 methods, preserving the first failed checkpoint.
[Qualification](tests/records/owned-wrappers/source-candidate/QUALIFIED.json).

Next admit private consuming wrapper inputs through existing Source helpers,
then separately consider wrapper returns, nested metadata and selected outcomes.
The original internal two-case and four conditional-terminal gates remain
prerequisites with distinct evidence. This development notation is not a
production syntax/default freeze. Preserve all copied record behavior,
public ABI and pending/host/view boundaries. Coordinate shared.py with Jeff before
edits; expose any concrete Core host-layout blocker as a separate minimal issue.
Freeze exact-instance/error/cleanup histories before production code, then qualify
both emitters and independent native observations. Files, locks, transactions,
buffers and SSH remain examples with distinct adapter prerequisites.

### Compiler scaling follow-ups

Jeff's [linear working-memory proposal](../docs/research/compiler-scaling-design.md)
was reviewed and merged intact at `8f7cc2d0f`. The subsequent implementation is merged intact through `d0a868da9`. It adds
subscriber inference, selective helper folding, sparse Core checks and streamed
publication. Author M5 results retain the cold-export +12.8% regression alongside
measured improvements. Local build/audit, affected Source/native controls and
publication checks qualify bounded behavior, not Linux performance or an optimal
compiler. Preserve the following obligations when extending those mechanisms:

1. Keep whole-entry auto/shared as controls while evaluating per-call-context
   materialization. Preserve the complete incumbent plan, hot constant-driven
   inline opportunities, actual snapshots, guards, lexical cleanup, native ABI
   and explicit view frames. Compare final generated behavior and representative
   native runtime, including builds without ThinLTO. A lower estimated cost alone
   does not establish faster output or a smaller complete deployment.
2. Replace repeated inference scans only with a subscriber worklist that preserves
   exact nominal equality, delayed field/pattern readiness, conflict diagnostics,
   lexical scope and any public finite refusal bound. Measure actual constraints
   visited on independent late-information chains and diamonds; retain successful
   answers and rejection behavior before claiming an incremental improvement.
3. Stream large products and maps with bounded retained fragments only after
   preserving file publication, deterministic naming, source-map associations and
   failure cleanup. Charge expanded output, scratch high-water, bytes read/written
   and re-analysis separately. Source-linear resident memory does not make required
   expanded output or arbitrary proof replay linear in time or total storage.

Core's admission/layout/window/loan algorithms remain primarily Jeff's workstream.
Coordinate shared contracts before changing them. For each Surface experiment,
record compiler stage time, edited rebuild time, aggregate peak memory, scratch
and emitted bytes separately from native speed. Preserve matched strong Core and
shared controls, prior414's +789metadata-byte bundle loss, and complete agent-task
costs. No default, optimum or minimum whole-agent2x result follows from the new
proposal or from smaller intermediate text.

Choose subsequent feature work from the unmet phase acceptance criteria below.
Broader resource/concurrency/traversal and general polymorphism remain real work;
completed prerequisites should not be recreated. Keep independent behavior tests
and stable-checkpoint regression runs proportional to the changed boundary.

[All-marked count scopes](tests/resources/count-four/scopes/README.md) (#410)
now admit the compact and informed complete-assignment propagation clients, with
selected API parity and13 Core procedures in either emitter. Frozen12 reused
histories plus one new Count3→51 holdout remain separate. Complete authored Source
measures695 explicit /422 initial compact /346 informed lexical units, excluding
EOF; this is not a Surface/Core, model-token or whole-agent gate. Every acquisition
must be marked; unmarked and while-only forms retain old limits. Historical N12
keep/replace source refusals have an informed adoption after two focused failures;
the originals remain unchanged. Each client now separately passes26 Reference/52
native observations,169 expected statuses and runner/supervisor0 at `573e169d9`;
the admitted routing mutation is caught by exact events. Same O2 fixture sizes
remain21,224 bytes, but shared O0 grows25,832→29,864; no timing/deployment gain
follows. Native plain-record entries have since qualified; signed numeric
semantics are the next bounded implementation slice above.


[Counted four-owner work](tests/resources/count-four/README.md) (#409) now passes
Source checks, both emitters and actual Core admission (13 inline/14 shared
procedures). The independent12-history packet and seven refusal actors precede
implementation. Only standalone implicit one-family graphs receive a derived
budget of four; explicit instances, imported opaque graphs, helpers and mixed
count/scope profiles retain their existing narrower bounds. Exact continuing
custody and the terminal consume-return/zero-trip exception remain. A newly
caught mixed using/unmarked acquisition counterexample is fixed by preserving
the count/scope restriction through both typed passes; its original failed test
is retained separately.157 count-focused methods pass normally and with optimized
Python; seven metadata/owner methods and81 units pass. D160/C171 changes no Core
operation/ABI/source lock. The committed receiver at `330b8ab8a` now passes 24
Reference/48 native observations,159 expected statuses and runner/supervisor0.
A separate admitted route mutation preserves sum/custody but fails exact events;
1,944 Source component methods pass at the stable checkpoint. Next evaluate a
shorter four-using/count Source candidate against all12 unchanged histories,
including complete source costs and preserved mixed/unmarked restrictions.


[Four ordinary opaque acquisitions](tests/resources/stack-four/README.md)
(#408) now have Source admission and initial physical-file probes. The ordinary
bound is four; counted/single-owner and incoming helper/provider-call bounds stay
one. Existing explicit keep policy retains the first public cause while the
independent observer logs every actual callback result. No implicit five-cause
packing or new runtime policy is selected. The 29 manual histories and two
separate entry guards precede production changes. Seventy-seven focused methods
pass in both Python modes; D159/C170 changes no Core source/ABI/trust grant.
The complete gate at `3bb5b8990` passes62 Reference/124 native observations,
407 expected command statuses and runner/supervisor exit0, including malformed
ordinary versus already-trapped cleanup, consumed-prefix traps and exact events.
A separate admitted read-order mutation is detected despite unchanged words.
The first mixed-Lean-cache failure is preserved; a targeted reference dependency
refresh repaired it without Source/model/oracle changes. Next freeze counted
work with up tofour ordinary standalone owners, keeping explicit instances and
imported opaque count helpers within their existing one-owner qualifications.

[Frozen-provider native groups](tests/build/library-provider-group/README.md)
(#406) now compose existing snapshots and ordered group selection. Two actual
development libraries pass 17 reused/subset C assertions; 41 affected methods
pass normally and under optimized Python. All selected entry/API pairs and exact
binding plans must agree after relocation; no first-entry shortcut is permitted.
D158/C169 changes no Core source, ABI or trust grant. The full receiver at
`e59a00ee8` passes actual child/supervisor 0: sixteen C consumers across ten
libraries assert 220 reused/subset calls; all 99 statuses and fifteen controls
match expectations. The original #405 refusal and bounded adoption remain.
Next inspect a scratch-only identical-C/header one-library LTO size/ABI control;
no timings or default change follow from that first probe.

[Frozen-provider builds](tests/build/library-provider/README.md) (#404) now pass
the corrected native receiver at `85d1edac8`: thirteen library consumers assert
171 reused calls, and all 74 command statuses match expectations. Original and
staged Source APIs/call plans agree, private Core scopes stay separate, ABA uses
captured bytes, and continuing edits refuse publication. Preserve the original
absolute-import diagnostic failure and correction, frozen numerical outcomes,
and separate staged-closure unit controls. D156/C167 changes no Core source/ABI.

[Native library bundles](tests/build/library/README.md) (#403) retain their
qualified single-entry behavior. #405 now packages existing Source-only export
groups into one native library with Core-generated headers and per-entry APIs.
Its full receiver at `577307112` passes eight matrix bundles / 88 repeated
assertions from 22 manual histories, 80 expected command statuses and 24 controls;
the wrong-export mapping builds but fails the unchanged consumer as required.
Twenty-three affected methods pass normally and with optimized Python. Next
consider complete frozen-provider groups using #404's staged authority; freeze
multi-entry selection/API and original/staged freshness controls first. Keep
providers, owners, host/mutable carriers and native records outside this initial
group mode; the separately qualified single-entry provider command remains.
This is a packaging capability. The earlier matched export-group study's mixed
small workflow gains and unchanged library sizes remain the performance control.

The [cross-root sharing review](../docs/research/cross-root-native-sharing.md)
finds that `export-local` still lowers each root separately and uses internal
wrappers without public headers. Do not switch commands or unify Surface names
and assume native sharing follows. First measure identical current C/header units
with an optional LTO treatment against the existing one-library control; preserve
compile/runtime costs and all guards. Explicit sharing requires coordinated
Source identity and Core all-roots planning, with every external root unconstrained.
The first identical-input GCC probe now reduces the UTF-8 O2 library from
18,984 to 15,024 bytes, but increases Os from 14,888 to 15,200. Eight unchanged
consumers pass; text size alone is insufficient. Keep defaults unchanged and
complete compile/runtime/symbol-version/held-out gates before backend promotion.
This S6 follow-up stays separate from ordinary resource-stack development.

A separate [same-object linker probe](../docs/research/native-library-layout.md)
finds14,736 versus5,832bytes for one library under compact mapping. Keep it an
S6 candidate: it changes segmentation and has not qualified complete bundle,
loading, dependency or broader policy costs. It is not a new default or a reason
to delay the next provider-aware implementation.

UTF8 standalone and imported std.utf8 gates (#401/#402) now pass103commands each,
144Ref/288native plus8/16separate controls; all28ELF pergate retired. Imported
numeric cohorts are explicitly reused. Standalone evidence is retained at8ca0cbc06;
module retention remains pending. This actual integration needed no Core changes.

[std.words](std/README.md) (#400) delivers ordinary checked total, equality count
and first-match lookup;24 manual cases pass48Ref/96native in85commands. Distinct
release retention is verified. Combined1902Source component methods now pass
following explicit reconciliation of four pre-existing stale expectations; no
production behavior rollback. Minimum whole-agent2x remains open.

[Counted readonly Words](tests/count-iteration/words/README.md) (#399) now compose
with complete all-Source standalone/helper-window graphs under S-ITER-003.
Twenty manual histories pass40Reference/80native in98commands;57focused normal/-O
and81units pass. Paired D154/C165 keeps Core source/ABI/lock unchanged. Provider,
forwarding, owner/record/host/Bytes and escaping carrier combinations remain open.
Retain exact original failures and raw evidence without delaying the next useful
implementation slice. Expand reusable ordinary Source algorithms only with
independent behavior/failure fixtures and honest total source/cost comparisons.

The independent ICO four-way comparison saves12 authored o200k tokens from
std.le but adds75 for public header factoring in one consumer. Private/local422
versus public/std.le485 authored and723loaded is a cost loss. Preserve this
counterexample; reuse alone does not qualify the minimum whole-agent2x gate.

[Source record/byte module graphs](tests/records/byte-modules/README.md) (#398)
are implemented `9af5a2519`, fixture freeze `7c441f6a0`. Defining-record/value-only
modules and pinned std.le share a complete checked Source DAG; scalar ABI and
native record refusal remain. The first module gate passes 24 explicitly reused
standalone answers, 48 Reference / 96 native observations, 133 commands including
two expected S_ENTRY. Fifty-five focused normal/-O and 81 unit methods pass.
All 32 executables retired. Paired D153/C164 changes no Core source/operation/ABI.
Retain raw receipts and coordinate the independent real ICO library-adoption/
complete-source-cost study; full authored/loaded/dependency source counts matter.

The earlier standalone record bridge (#396), std.search (#395), word-window DAGs
(#394), byte DAGs/public edits (#392), std.le (#393), std.be (#390) and full-word
counts (#389) are delivered and retained. #397 real ICO behavior and Darwin
#391 document-key routes are independently delivered; Linux #391 is retained.
Do not recreate bounded prerequisites, combine repeated route histories or turn
shorter wrappers into a whole-agent claim. Existing strongest Core controls and
negative costs stay intact.

Continue useful bounded composition and independent behavior/failure tests.
Resource/host/Words/prototype/forwarding, borrowed record fields and native record
ABI are not granted by this record module rule. Broad resources/concurrency,
native refinement, production compiler/deployment and complete minimum 2×
whole-agent gate remain open. Check focused changes promptly and broaden at
stable integrated checkpoints, preserving all original failures and source pins.

### Current Core dependencies

Core is ahead of Surface in several mechanisms; avoid treating all unfinished
Surface features as Core blockers. Inspect and qualify the exact interface for
each slice rather than assuming a model or library implies its native guarantee.

| Can progress in Surface now | Needs joint Core/interface/runtime work |
| --- | --- |
| Syntax, local inference, diagnostics, editor context and complete agent-cost tests | Final runtime/linking/deployment size and matched application performance |
| Existing generic collection operations and bounded Source instantiation | New layouts, calling-convention guarantees or specialization contracts |
| More synchronous owner/duty/protocol profiles | General async operation states, cancellation and actual OS adapters |
| Pure copyable record adapters and entry guards | Public native layout/ABI review and unsupported transport shapes |
| Basic syntax/lowering against existing channels, workers and joins | Broader structured-concurrency semantics and runtime integration |
| Existing Core byte/text algorithms, including the UTF-8 connector | Missing primitives or defects demonstrated by independent integration tests |

These are work dependencies, not additional delivered Surface guarantees. Keep
Surface implementation moving while specific joint requests are coordinated.

### Retained November 12 checkpoint

November 12: private scalar records, private library composition and acyclic
nested copyable products now lower through actual Core/Reference/native paths.
The [record guide](tests/records/README.md) separates original and reused histories,
privacy/context checks and informed layout limits. Core code and public scalar
ABI remain unchanged. [Private record input inference](tests/records/inference/README.md) now reuses
exact nominal facts from calls and closed contexts without field-name guessing,
public inference or ownership exemptions; explicit/inferred pairs emit identical
Core text and14 Reference/28 native reused observations pass. [Public copyable records](tests/records/public/README.md) now expose closed
Source contracts while record-valued helpers remain Source-only and scalar native
wrappers keep their ABI. [Irrefutable bindings](tests/records/bindings/README.md) now avoid repeated
projections/helper evaluation while preserving snapshots. The separate vector
actor distinguishes one effect from an admitted duplicated policy after an old
syntax baseline. [Private record/outcome composition](tests/records/outcomes/README.md) now
passes its independent Source/runtime gates; typed-local layout regression,
original/informed/status cohorts and reviewed diagnostics remain separate.
[Public Source record-outcome contracts](tests/records/outcomes/public/README.md)
now pass independent metadata/privacy/nominal and actual Reference/native gates.
Compound helpers stay Source-only; scalar Result entries in record graphs retain
the legacy ABI. [Private mixed payloads](tests/records/outcomes/mixed/README.md)
now preserve logical arity and cumulative bounded leaf intervals through actual
Reference/native tests. The [outcome evidence batch](tests/records/OUTCOMES-20261112.md)
now restores729 members exactly. [Public mixed contracts](tests/records/outcomes/mixed/public/README.md)
now pass privacy/nominal/API/native gates. Its original inline slot-limit failure
and informed direct-forwarding calibration remain explicit.
[Record-valued Result errors](tests/records/outcomes/errors/README.md) now preserve
complete faults through both success-width directions, with separate legacy Err0
and incomplete-transport controls. [Copyable record patterns](tests/records/patterns/README.md)
now reduce match scaffolding under existing terminal/snapshot/scope rules.
Separate Source-only and runtime cohorts remain explicit. The [vector effect discriminator](tests/records/patterns/actor/README.md) now passes
6 Reference/12 native under existing admission. The [stable milestone](tests/records/PATTERNS-20261112.md)
now restores954 members exactly. [Checked one-hop host reads](tests/host-fields/README.md)
now pass independent component/Core/Reference/native gates under #348/#74.
Explicit numeric-domain guards, exact Bool and observable Host callbacks retain
the existing by-value host ABI. Static, safe/raw and native-only dynamic cohorts
remain separate. Nested/owning/generic/native compound transport and complete
cost gates remain open. The [real direction policy](tests/host-fields/policy/README.md) now passes20
Reference/40 safe+40 raw native using four explicitly reused histories. #349 now implements [bounded nested host paths](tests/host-fields/paths/README.md)
after independent inputs and actual baseline-first qualification. Typed child
handles and callback order retain the existing host ABI; traversal/indexing
remains separate. [Host slice scalar paths](tests/host-fields/slices/README.md)
now cover checked lengths and one indexed record leaf, preserving receiver/index
order and failure cleanup through actual baseline-first qualification. [Direct checked text comparison](tests/host-fields/text/README.md) now adds
byte-exact equality/inequality with retained-left failure cleanup. Subsequent direct/captured Source ordering gates below qualify only stable
values, without getter purity or identical prefetch/callback histories; full
traversal/ordering replacement remains separate. Select broader
collection extensions against actual required operations. Do not infer ranges,
getter purity or stable snapshots from host schemas.

The [direct-field ordering composition](tests/host-ordering/fields/README.md) now
passes all36 exactly reused stable cases with the old public API, without new
compiler semantics. Its source-count diagnostic improves primary authoring but
shared setup/full-agent costs remain open. [Leading function captures](tests/host-fields/captures/README.md) now retain exact
record/slice fields once with typed provenance and function-return/trap cleanup;
outer captures survive loop exits/callee boundaries. The [captured-root ordering composition](tests/host-ordering/captured/README.md)
now passes the exact36 stable cases through actual Core/Reference/native. Its
prefetch schedule differs and source adds nine tokens; callback/error/fullword
parity and minimum whole-agent costs remain open. [Indexed initializers](tests/host-fields/captures/indexed/README.md) now pass their
independent partial-initialization gate:80 Reference/160 static+12 dynamic per
safe/raw route. Keep nested/interleaved/captured-receiver captures separate.
Next investigate full-word named numeric domains before expanding lexical views.
The existing u32 range prevents physical add/multiply wrap; preserve checked
mathematical and intermediate-failure semantics with independent boundary controls.
Separate range limits from count/capacity/ABI budgets; do not simply raise a constant.
Do not silently grant child actuals/storage/escape or scalar writeback.

Keep implementation moving in small cohesive Conventional Commits. Use focused
correctness/full-flow checks during work and batch broader evidence/audits at
stable milestones. Minimum 2× whole-agent efficiency and full deployment parity
remain open; syntax savings alone do not satisfy them.

## Numeric continuation

The [full-word gate](tests/numeric/full-word/README.md) now passes independent
math, native/portable, exact JSON/API/context/editor/CLI and narrow compatibility
checks. Current count/adapter/capacity limits remain unchanged. The [prior source
review](../docs/research/full-word-checked-arithmetic.md) is retained with its limits.

[Division/remainder](tests/numeric/division/README.md) now passes original28/six
runtime and separate informed16 loop composition. Only the selected Source result
is guarded; unused internal0 is not a domain value. Core/ABI and exact tool wire
stay unchanged.

The [contextual operation-literal correction](tests/numeric/contextual-literals/README.md)
now preserves checked arithmetic when an unstored constant exceeds its inferred
nominal interval. Keep actual literal bounds distinct from stored-value facts in
future analyses; [the review](../docs/research/operation-constants-and-value-bounds.md)
retains the real pre-fix failures and independently specified correction.

Eager numeric &,|,^ now pass the [finite bitwise gate](tests/numeric/bitwise/README.md)
with same-nominal selected bounds and no transport overflow. Fixed precedence
preserves arithmetic/comparisons and contextual count/Bytes separators; Bool
logical short circuiting remains distinct from eager0/U masks. Existing Core
word operations suffice. [Checked shifts](tests/numeric/shifts/README.md) now pass
independent count typing, modulo64 refusal and actual-data lost-bit gates through
both Source routes, Reference and native O0/O3. Direct literal counts have no
public numeric default; unanchored computed counts remain explicit limitations.

Next compose Bytes/count/helper windows and checked bit operations in a small
CRC-32 kernel. Freeze independent answers and compare with existing optimized
Core stdlib CRC, preserving provider refusal/window trap/input immutability.
Both requested helper routes may share checked Core frames; do not present them
as independent algorithms. Correctness precedes performance/token claims; this
composition adds no language syntax, runtime, Core API or edition by itself.

## Retained qualification history

The [registered E05 maintenance diagnostic](authoring/resources/maintenance/results/STUDY-01.md)
now passes all four first submissions with complete comparable meters. Full
Source/Core costs 3,010/3,118 provider tokens; focused Source/Core costs
3,575/3,157. Both source and request-cost screens miss the minimum 2× target.
The larger focused Source packet did not improve first-attempt success here.
Keep this negative result and the earlier controls; another paid repetition of
the same tiny successful edit is not the next development step.

The completed [separate-helper composition](tests/pattern-scope-composition/CONTRACT.md)
retains its809-command/102Reference/204native runtime and separately qualified
157 optimized products,58 CLI/edit calls per Python mode and70 followthrough
commands. All evidence retention/saved inspection is complete; do not rerun it
as an unfinished prerequisite or reinterpret historical C12 as current admission.

The next [same-function contract](tests/pattern-in-scope/README.md) was frozen
before implementation at6e5/e2a/e7a. Its bounded continuation transform now
passes70 affected Source tests normally/-O and a final1,893-test Python run.
One root-defined scalar Result pattern follows one using marker in the immediate
block; typed single-owner restrictions add no custody exemption. Ordinary type,
duplicate and resource errors keep precedence, and fresh final ordinary checking
and both cumulative8192 budgets remain mandatory. Five informed review controls
close accidental named-sum/explicit-target/taking-RHS admission and preserve
root/imported helper distinctions. Owning/VariantCall and broader profiles keep
their explicit limits. Paired draft99/contract110 records this Source change.

The actual optimized-Source [runtime campaign](tests/pattern-in-scope/results/runtime-summary.json)
now passes at its fixed producer `fbdfa48b5`:2,612 validated commands,80 units,
352 Reference/704 native O0/O2 observations and160 retired outputs. Original
manual literals, genuine R07 refusal and exact declaring grants are preserved.
Independent saved inspection passes on original and standard-restored evidence
in both reader modes;20 coherent faults refuse with40 immediate positives.

The subsequent #318 stack repair is a separate Source change at `62eaa0e1`,
not a new runtime producer. It preserves budgets and admitted products while
returning `S_LIMIT` for oversized flat chains. Seventy-four affected tests pass
normally/-O; the prepared checkout passes1,897 Python tests at `36b0c7196`.
The closed reviewed compiler delta is `8bb6368d7`. No Core operation, ABI, runtime
root or production syntax default changed.

The [follow-up qualification](tests/pattern-in-scope/results/followups-summary.json)
now passes: 452 normal-Source product actors at `ab9ed05a6`, 58 ordinary CLI/editor
actors per Python mode, and 47 actual edited-file actors at `f38e43c6a`. All 80
Core/map/C pairs and 84 complete snapshots correspond before historical runtime
reuse. The real atomic editor pair passes six Reference/six native observations;
both owned outputs are retired. Source-fix and follow-up evidence is downloaded,
standard-restored and byte/mode verified. Original producers and first helper
failures stay distinct; remaining build/audit raw retention is separate.

The frozen [internal scoped-origin plan](tests/context/scope-origins/PLAN.md)
now passes its bounded Source gates at `421180d8b`: 29 manual facts, 126 affected
tests per Python mode, 1,926 full normal Python tests and 816 guarded product
operations. All 320 complete Core/map pairs and 64 refusals match their retained
baselines. Independent R01 review exposed and closed a missing retained-expression
partition; exact raw parents/slots and generated placement are now checked.
The [summary](tests/context/scope-origins/results/source-summary.json) retains
original failures and producing pins. No new Core/native execution or runtime
reuse claim follows. The trace remains default-off and public context/editor/
captured behavior stays unchanged.

The useful [conditional-recovery task](tests/context/scoped-recovery/README.md)
is frozen before feedback: ten main histories, three neighbors and three review
additions, plus informed Source candidates and a legitimately factored Core arm.
Both Python modes pass Source admission/current-index/complete-product gates;
fourteen actual Core checks/full public snapshots also pass. Its
[prerequisite summary](tests/context/scoped-recovery/results/prerequisites-summary.json)
retains exact producing pins, static/authorship limits and verified receipt assets.

The [bounded runtime gate](tests/context/scoped-recovery/results/runtime-summary.json)
now passes all 662 commands at `03912cf88`, with 97 Reference / 193 native
observations and 37 owned executables retired. Independent manual literals,
physical identity, cleanup, sentinels, ABI/grants and admitted wrong-behavior
controls remain intact. Both initial harness failures and restored raw evidence
stay separate from the successful producer.

The [captured-observation positives](tests/context/scope-origins/captured/results/positive-summary.json)
pass sixteen actual workers against the conservative 39 compiler/43 total member
closure. Complete replies, runtime, loaded identities and old-edition dependency
association match the independent packet. Preserve all source labels, the old
38-member installation and the complete 16 KiB cap. The separate
[static owner gate](tests/context/scoped-recovery/owner-misuse/results/summary.json)
passes eight actors at `340fc3fc0`, with exact Source/Core refusals and admitted
positives. The selected
[ordinary fault subset](tests/context/scope-origins/captured/ordinary/results/summary.json)
now passes two direct calibrations, forty workers and 630 saved-reader calls,
with original/restored inspection and exact retention complete. The initial
diagnostic-prefix failure and consumer byte-comparator error remain retained.
The next [trusted-variant packet](tests/context/scope-origins/captured/variants/README.md)
freezes three interventions and twelve paired workers before executable source.
Known sources, full43 external maps, fixed recipes, profile identities and the
complete-reply receiver now pass their bounded source/data gates. Actual worker
qualification now passes twelve paired workers at `be7b5b589`, with independent
original/restored saved inspection and all139 release members verified. The thirteen complete
causal groups remain open despite the successful ordinary and saved-data checks.
Actual mixed-body tool edits and full failure-inclusive agent costs stay separate;
no production syntax, resource guarantee or minimum 2× win is implied.

The [N07 healthy prerequisite](tests/context/scope-origins/captured/n07/healthy/summary.json)
passes four workers with original/restored saved inspection and all 83 release
members verified. The next [late-origin manual](tests/context/scope-origins/captured/late/README.md)
freezes sixteen fresh healthy/fault workers for source bytes, import closure,
loaded-module identity and checked-model integrity before executable variants.
The sixteen-worker cohort now passes at `414436956`, with eight healthy and
eight intended refusals. All 128 raw-run members restore exactly and saved
inspection passes both Python modes. Preserve its null independent inner-process
count; do not rerun this completed producer as a pending prerequisite.

The next public custody path can reuse the existing body writer. The shipped
provider-bound `edit inspect --context` already joins checked signatures with
the body and edit revision; it does not expose flow-sensitive custody facts.
A source-only review against `48600144e` finds 38 of the captured 39 compiler
members unchanged from `5408a710b`. Only the reviewed #310 parser changes
(`ba0f27482`), adding 417 bytes. This is a bounded migration candidate, not
behavioral equivalence. The separately selected full map and
[installation gates](tests/context/scope-origins/captured/parser95df/SAVED.md)
now pass independent controls and real metadata in both modes, plus one data
encoding. All 73 retained members restore exactly; no captured parser/worker ran.

The new policy, 43-member map and independent unclosed-block/EOF/match diagnostics,
valid resource counterparts, `core` lookahead and budget controls are frozen.
Next bind their actual Source/worker paths and full replies before execution;
preserve every historical capture. The explicitly historical `540c` query remains
a separate candidate for the bounded Reader metadata; current Core115/native
authority does not follow. Select the public inspector/joiner as separate code
outside the captured namespace, and compare complete provider interfaces as well
as source closures across that join.

A real public consumer must own the producer invocation, exact request, full
reply and source/provider/runtime/selection association. The old fixture receiver
compares eight fixed cases; presentation codecs and saved stores supply no
authority for a new arbitrary supported selection. Freeze independent new-site
facts and malformed/stale/full-frame refusals before implementing that consumer.
Keep its custody basis distinct from the ordinary edit revision, then qualify an
actual worker-body edit through the existing writer and independent behavior
tests before complete cost measurement. Reuse unaffected completed evidence by
explicit source review; do not repeat large runtime campaigns solely for this
parser diagnostic delta. No minimum 2× result is established by this plan.

The private inspection capture/final-check refactor now passes 65 affected tests
per Python mode, preserving the existing public signature, same-model context
and writer. Bounded authored selector parsing is implemented separately; the
public flag and custody join remain unfinished. Let the future custody opt-in
imply context and the selected sealed route. Expanded correctness output may
exceed 32 MiB: complete 16 KiB worker admission does not bound the entire public
reply. Require separately bounded lossless presentation before agent-cost or
default promotion; preserve full interface/freshness checks and existing
`--expect` semantics.

After that correctness pilot, evaluate the separately contracted
[single-producer inspection candidate](../docs/research/agent-authoring-and-deployment.md#candidate-after-the-custody-pilot-one-inspection-producer).
It may remove duplicate host checking/provider observations only by replacing
their inspection authority with a newly approved producer and complete bounded
delivery. Preserve existing error priority and revisions deliberately; no cache,
four-to-two speedup, default or syntax change is established.

The [staged schema-writer proposal](../docs/research/staged-schema-maintenance.md)
offers a genuine later maintenance task with an independently reviewed production
oracle, consuming-close and ordering controls, and a compact factored Core
comparison. Freeze its exact nonempty input/adapters/held-back grader and symmetric
retrieval before any study. No paid/timed run, counts or default is selected.

The [existing-propagation A candidate](tests/context/scoped-recovery/contraction/results/source-summary.json)
passes the separate bounded ordinary Source gate: sixteen loads, 32 complete
API comparisons, sixteen emissions and exact normal/optimized products. Its
63-member evidence asset passes standard restore and bounded saved inspection.
The body saves twenty tokens while Core text grows slightly; fresh native size,
performance and complete task cost remain unmeasured. Preserve both findings.
Core114 source is integrated at `6931e5d90`. Its actual Linux
[build and five-actor intake](tests/context/scoped-recovery/contraction/TOOLS.md)
now pass at producing HEAD `b69645b1f`, including the exact complete Reader
snapshot, 9,959 theorem-dependency audit and independent conditional-duty checks.
The four tool objects and approval are fixed at `372c80cc9`; all 45 raw evidence
members restore exactly. The separate Linux helper now passes six real
owned-process cases and outer supervision at `2c479b430`; all59 release members
restore exactly. Independent A-driver review closed the mutable actor-alias and
actual-interpreter binding gaps before any target. A's four-artifact gate now
passes all 176 actors at `039b41e5f`, with 28 Reference/56 native observations,
eight safe output retirements and exact restoration/saved inspection of all555
release members. The fourteen histories remain unchanged. Existing
fbc/540c observations retain historical authority; no earlier runtime claim is
relabelled for these new tools. The generic process-helper race and portable fix
remain tracked separately in #325.

The [source screen](tests/pattern-in-scope/SOURCE-COST.md) counts190/194 pattern
tokens versus260/266 for the helper, or445/449 versus515/521 with the provider.
This informed Source comparison is not a direct-Core/whole-agent minimum2× or
performance result. Prioritize useful composition and necessary context over
punctuation; preserve the negative E05 result and original expected values.

Earlier qualified checkpoints below retain their original producing revisions
and evidence limits; they are not unfinished prerequisites to rerun.

The bounded [counted closed-instance extension](tests/collections/counted/RUNTIME.md)
now passes its finite gates and verified retention. It reuses S-LIBRARY-002 rather
than restoring an adapter: one private family, exact continuing custody, scalar
snapshots and Source acquisition outside active loops. Each Python mode passes
22 admission actors, 142 Reference / 426 native primary observations, eight
admitted wrong-Core controls and 62 normal tool actors. An exact edited client
separately passes two Reference / six native observations on an existing literal.
Original 32 histories, seven additions, the while control and edited reuse remain
distinct. The [summary](../docs/research/results/surface-count-instances/summary.json)
links exact pins, the first receiver failure, 14 offline corruption controls and
the verified 2,486-member private release. D95/C106 adds no Core implementation,
ABI, source-lock, cost or native-proof change.

The [separately approved installed refresh](../docs/research/results/surface-custody-context/installed-refresh-summary.json)
now passes its selected execution, offline/corruption and verified-retention
gates. The old 38-member installation remains unchanged. Authored indexing still
excludes explicit instances/targets; a vector facts case needs its own independent
index contract. No public context/basis/edit authority follows from installation.

The [focused-delivery experiment](tests/context/focused-delivery/CONTRACT.md)
passes its pure protocol and disk-store components. The newer
[actual positive slice](../docs/research/results/surface-custody-context/focused-real-positives-summary.json)
passes four unchanged approved workers per Python mode and both explicit delivery
paths. The full bounded REAL composition now passes eight actual workers and ten
controls per mode across all six refusal groups; the full outer 16 KiB limit
stays a prerequisite. Do not let downstream omission rescue overflow.

The [six-edit runtime gate](../docs/research/results/surface-custody-context/focused-edited-runtime-summary.json)
now passes both complete 1,064-actor campaigns on integrated Core, with 114
Reference / 342 native observations and 108 safe output retirements per mode.
The independent saved reader passes both reader modes on both original and
standard-restored datasets. The thirteen frozen corruption controls now pass both reader modes with an
unchanged-copy positive before each fault and exact preselected refusal causes.
The [atomic editor gate](../docs/research/results/surface-custody-context/focused-editor-summary.json)
now passes both modes: six accepted bodies, three invalid and three stale
refusals, with exact physical preservation. The separate
[facts/edit integration](../docs/research/results/surface-custody-context/focused-facts-edit-summary.json)
passes twelve fresh captures around six real edits against the complete manual
records frozen at b10c8283c and the frozen transaction contract.
The E05 syntax repair remains informed; preserve original
failures, frozen nineteen answers and equally factored Core controls. Runtime
behavior does not erase Core nominal/refinement/exact-owner static gaps.
Receipt lookup grants no freshness or edit authority. No complete-task cost
or minimum-2× result follows from these finite gates.

The [preregistered component screen](../docs/research/results/surface-custody-context/focused-delivery-screen-summary.json)
counts all 44 historical successful replies with both pinned tokenizers. In the
normal dataset, standalone dependencies use 41,349 `cl100k_base` tokens versus
4,029 for existing compact facts. Counts are nonadditive diagnostics, not valid
replacement replies or task savings. Reuse the facts codec and investigate
controlled dependency delivery before more semantic shorthand. Charge teaching,
receipt retrieval, verification, failures and repairs against equally focused
Core/full-source controls; minimum 2× remains open.


Checked serial count iteration (S-ITER-001) is implemented and
[qualified on a finite independent corpus](tests/count-iteration/README.md).
The separate Source `9c49a7393` / actual Core `0e10d74fa` replay passes 60
histories, 240 Reference / 480 native observations and 37 refusals. Its explicit
Rust compiler-thread setting and first failures remain recorded; default-stack
compilation is still open in #304. These results are functional evidence, not
source-cost, runtime-speed or deployment-size acceptance.

Bounded count/ordinary-owner composition is implemented at `ee1412834` and
published with paired D90/C101 at `a60355743`. Full Python development validation
passes 1,643 tests; the emitter and Core ABI are unchanged. The bounded profile
now passes its independent finite contract and informed follow-ups. The
[preregistered R1 contract](tests/resources/count-iteration/CONTRACT.md) binds
69 intended histories / 36 refusals at `7a9aa1b85`, with separate preheader
6-history / 6-refusal and representation 4-case cohorts. Existing while/provider/API
prerequisites passed before implementation. The committed 75-history replay now
passes 300 client Reference / 900 native observations, 108 builds/retirements and
45 Source refusals at Source `df1622d50` / actual Core `a60355743`. Independent
normal/optimized audits reject 23 corruptions per mode. The
[receipt](../docs/research/results/surface-count-resource/runtime-summary.json)
keeps the original run distinct from the separate
[informed supplement](../docs/research/results/surface-count-resource/supplement-summary.json)
passes four high-bit aliases and the narrow immediate-payload-guard obligation;
the [wrong-program controls](tests/resources/count-iteration/counterfeits/README.md)
and [normal editor/context/freshness replay](tests/resources/count-iteration/normal-tools/README.md)
also pass at their recorded pins. Complete-source and whole-agent efficiency
remain open. Preserve exact entry
custody across continuing endpoints/backedges/break/continue, separate terminal
function returns from zero-trip exits, and check transitive acquiring helpers
inside active loops even when the entry owner tuple is empty. Preregister safe
admission migrations instead of rewriting the old negative packet. Start with
one ordinary owner and explicit terminal; failure scopes are separately gated.
General resource profiles, including SSH, remain required. Count comparisons
still grant no host-storage validity, stability or purity fact. Follow with
matched complete-source and held-out agent accounting; 2× remains a minimum.

The [opaque-helper composition](tests/collections/counted/modules/README.md)
now admits count loops in retained-edit helpers for one canonical
resource family/provider. Complete original and linked declaration partitions
are rechecked; public owner APIs remain Source-only. Four positive source shapes
and six independent runtime histories cover captured endpoints, aliases,
allocation refusal/error zero and trap cleanup. The separate module-authority
controls preserve complete unused declarations and recheck changed helper modes.
This removes a real composition restriction without new grammar or Core ABI.
The separate [importing-helper extension](tests/collections/counted/imported/README.md)
now admits ordinary retained-edit helpers in importing modules too, with the same
sole family/provider and visibility checks. Its six reused histories pass 20
Reference/40 native observations; it introduces no new resource capability.
Count-bearing owning callers, multiple families, scopes, operations and
host/span mixtures remain excluded; broader admission needs its own behavioral
contract, not removal of the profile preflight. Full task-cost gates remain open.

The [sequential-family extension](tests/collections/counted/sequential/README.md)
now registers each canonical family without an arbitrary two-family ceiling,
while retaining the one-live-owner budget and per-family binding authority.
Thirteen independent methods and both while/count Reference/native flows pass;
three-family and same-module discriminators remain separately labeled Source
checks. Historical two-family misuse N05 now reaches its preexisting nominal
S_TYPE obligation; old predictions remain unchanged. No full agent-cost gain is
claimed. Next execute the already planned private consuming-helper slice so
resource clients can factor complete drain/finalize policies using `take`.

The [private consuming-helper slice](tests/resources/take-helpers/README.md)
now factors complete ordinary drain/finalize policy using existing `take` syntax.
Argument guards precede transfer; the helper owns settlement afterward. Existing
edit/prototype/operation-unit paths remain distinct. Frozen and post-freeze
caller-prefix histories pass separately through actual Core/Reference/native
execution. Public consuming bodies and owning-result helper transport remain
unimplemented. Compare complete helper/client/provider costs against equally
factored Core before any compression claim.

The latest bounded [projection-group trial](tests/projection-catalog/accounting/README.md)
is implemented and independently qualified. Fresh Source/explicit/Core controls
pass 115 Reference/230 native observations over 23 histories. Group Source costs
157/159 root tokens and 1,093/1,096 with common provider/host files, versus
compact Core 251/252 and 1,187/1,189. This small diagnostic misses 2×; the older
full-ordering A3 complete-scope loss remains unchanged. Signature reuse removes
9/11 tokens against exact prototypes, with identical emitted products.

Prioritize useful body-level composition and necessary-context reduction next,
with independent contracts before code. Price real distinct tasks and equal
Core factoring. Apply the [setup-cost feasibility screen](TOKENS.md#screen-setup-costs-before-another-experiment)
before another source study: unchanged client reuse cannot reach 2× when its
per-client Core cost is already less than twice Surface's. For the new count/
owner profile, qualify a compact handwritten Core control with the same entry
guards, ordinary errors, cleanup and malformed-provider behavior before counting;
generated Core is not that control. The selected
[complete owner/count protocol](authoring/count-resource/PLAN.md) preserves both
exports and all twenty legacy histories, with static-guarantee differences
explicit. Its [complete qualification](../docs/research/results/surface-count-resource/cost-summary.json)
now passes 168 Reference and 504 native observations; six admitted wrong
policies and both actual ABI counterchecks also pass their separate gates.
The first incomplete cleanup attempt remains separate. Freeze the whole-file
accounting inventory before counting, charge shared setup symmetrically and
report SDK and qualification infrastructure separately. The
[frozen count and blind recount](authoring/count-resource/accounting/RESULTS.md)
now agree:548/549 Surface root tokens versus700/701 compact Core;803/804 versus
955/956 with the provider. Every selected scope misses2×, and negative C−2S
means unchanged client reuse cannot repair it. Prioritize larger reductions
in actual resource/error policy bodies and necessary context over declaration
or punctuation savings; qualify distinct tasks with equal Core factoring.
The separate [structured-loop latch optimization](../docs/research/results/surface-for-latch/summary.json)
now passes its original scalar, owner and exact artifact gates: only 35 unit-latch
guards disappear across 32 products. Every other guard, Binding identity, scalar
snapshot and trap handler remains. The arithmetic lemmas do not prove the
frontend/native bridge; accumulator bounds need their own recurrence argument.
Fresh integration with the incoming native-host ABI has separate build pins.
No token, performance or size advantage follows from these functional checks.

The bounded count/keep-replace R2 composition now passes
[candidate admission](../docs/research/results/surface-count-scopes/admission-summary.json),
[39-history runtime](../docs/research/results/surface-count-scopes/runtime-summary.json)
and [normal-tool/edited-client qualification](../docs/research/results/surface-count-scopes/tools-summary.json)
at their distinct source/tool pins. Acquisitions inside active loops and the
other profile exclusions stay closed. Original R1, 34 R2 histories, five additive
histories and one informed edited program remain separate; no new cost or
performance result follows.

Continue the [resource-policy and focused-context experiments](authoring/resources/scope-and-context.md).
The [selected custody-entry prototype](tests/context/custody/README.md) now passes
its internal Source-only gate: 18 focused groups normally/-O and 1,728 full Python
tests at `a806eb032`, with independent mutation findings retained. It does not
publish context facts or an edit token. Before that public step, qualify the
[actual compiler/query basis](../docs/research/checked-context-provenance.md):
whole Source/provider/interface capture, controlled loaded code, artifact/build
correspondence, profile/selection/limits and final freshness. A captured installed
tool is a separate candidate from a mutable development checkout, not a hidden
weakening of the same dependency claim. Preserve existing default replies and
revision definitions; edited-client Core/Reference/native gates precede costs.

The [combined follow-up](../docs/research/results/surface-custody-context/combined-controls-summary.json)
passes seven bounded installation/failure causes and the current checkout's
Source file availability fix. The old captured compiler remains explicitly old.
The separate updated installation is now qualified at the bounded scope linked
above. Focused delivery must preserve every dependency through an inspectable
complete receipt and keep expanded fallback explicit. Public context, actual
edited-program behavior and complete task costs retain separate gates; compact
transport alone establishes no 2× win.

The [lossless format study](../docs/research/results/surface-custody-context/custody-format-summary.json)
now passes four manual pairs, all eleven retained states and whole-reply replay.
Full old debug replies save only about 6.1–6.3% tokens. Keep this as an internal
candidate; it selects no public default or whole-agent result. Prioritize fair
necessary-context/basis delivery and useful ordinary error/resource composition.
Retain the complete dependency record and price every receipt retrieval and
verification; Core receives equally focused tools. First try explicit retained
work/copyable-result helpers for lossless Open/Read/Cleanup/Both before proposing
grammar, preserving consumption and trap order and independent full-flow gates.

Existing retained `scan`, consuming close and copyable `join` already express
lossless ordinary outcomes in the historical count-resource control. Keep that
strong baseline; removing its unused helpers is not a solution to the failed
whole-source gate. A scope-selected explicit ordinary-exit mapper remains a
separate experiment. Preserve Open,
Read, Cleanup and Both, error zero, consumption before a later mapper trap,
complete parsed-graph checking and equally factored Core controls. Freeze its
source alternatives and behavior before implementing syntax. No new spelling,
source ratio or whole-agent gain is promised.
Keep public adapters and incoming-word projection policies as
separate candidates, without assuming tiny declaration savings establish the
aggregate or whole-agent target. All resource/concurrency/traversal obligations
and their explicit host/driver trust boundaries remain in force.

The [Source helper-window extension](tests/libraries/borrowed-bytes/helpers/README.md)
now composes call-local read-only windows through ordinary helper bodies using
existing Core procedure frames. It has independent preimplementation outcomes,
94 Reference/564 native Source observations, admitted translation counterexamples,
and separate import/editor/Fault checks. Both call-strategy requests reuse that
same fallback; this is bounded integration, not two independent implementations.
Keep expanding useful Surface composition over already implemented Core
capabilities, with independent behavior tests before each admission change.
General values/collections, resource/concurrency, host/traversal and held-out
whole-agent gates remain open. The detailed receipt index preserves separate
source/tool pins and later informed controls.

An earlier bounded connector is [read-only word spans](../docs/research/readonly-word-spans.md),
tracked by #303. Core already provides `read_at`, `count_words` and `retry_cap`;
the initial proposal forwards one whole synchronous root without stored,
mutable or escaping views. Its raw unsigned-64 carrier is an existing ABI
boundary, while Source scalar domains keep their `2**32-1` limit. Do not infer
whole-span element validity from selected scalar output guards or add an
unmeasured entry scan. A future semantic-domain span needs an explicit scan or
certification contract. Result alignment/liveness are host duties, not invented
checked refusals. The explicit `view input:Words` development trial is implemented locally at
`07f7fd7ed` and qualified through Source/Core/Reference/native, host,
editors/freshness and admitted counterexamples on integrated Core `3599b2de7`.
The [receipt guide](tests/libraries/word-spans/README.md) records exact pins and
failed attempts. Production syntax and broader view composition remain open.

The [first behavior freeze](tests/libraries/word-spans/CONTRACT.md) separates
direct Core observations from prospective Source outcomes. Core preparation
and the explicit error-field adapter pass. The separate 63-case Source freeze
now passes 72 admission jobs, 82 emitted Core admissions and 23 unchanged raw
refusals at the initial implementation. Preserve those earlier pins while
qualifying the incoming Core, native behavior, hosts and editors. Preserve Core host-record/traversal and #34
search ownership; no new Core operation is currently required. Shared specs and
normal tools must be reviewed before any frontend admission change.

Next, continue [host-record ordering #74](../docs/research/host-ordering-contracts.md).
The first metadata-only prerequisite now retains named host schemas through
selected Core queries; it does not admit host records into Source. The
[host control gate](tests/host-ordering/README.md) now passes 60 fresh Reference
and 120 native Rust observations on the independent literals. Its separately
retained first-build failure required an observer lifetime correction, with no
Core or answer change. The explicit Source forms, selected payload guards,
helper forwarding and rejected escape/mutation/target cases were then frozen
before compiler admission. Reuse original host objects and exact
Core metadata; keep packed/prepared-token costs and the later Source-authored
algorithm/token gate separate.

The [checked host-kind prerequisite](../docs/research/host-kind-metadata.md)
exposes authoritative `hostView: true` on empty/unused schemas as well as called
ones. The [41-case Source trial](tests/host-ordering/source-plan.json) requires
that exact marker, complete public schemas and retained provider provenance;
thirteen additional authority controls specify rejection of missing/malformed
markers and unsupported visibility. The [preimplementation baseline](../docs/research/results/host-source-baseline/summary.json)
now records 41 checks/APIs with two legacy successes and 39 refusals. Parser
preparation first represented explicit host types behind temporary gates.
The integrated development frontend at `2f6b6990b` now replaces those gates with
checked schema binding, module/API/context identity, selected payload guards and
typed callable forwarding. All 1,253 Python tests pass; a dirty development
pilot checks 38 actual Core clients. The first guarded runtime replay at
`3ab059929`, with actual tools `69b1e55aa`, now passes 74 Source-case/input
histories through 148 Reference and 296 native observations across both styles.
All 60 Rust binaries are retired. The later bounded gates now pass eight target
product-preservation controls, six stale/two invalid editor refusals and separate
admitted ABI/behavior mutation controls. Editor body changes add 24 Reference/48
native observations; ten semantic mutants add 14 Reference/14 O3 native
observations, with four ABI controls stopping before execution and two nominal
refusals scored separately. The first editor import-preflight failure and its
fixture-only relative-import correction remain recorded. All 26 later Rust
binaries are retired. Next put the ordering decisions in Source over transparent
Core accessors, preserving the original 36 literals and charging accessor
implementations/setup in complete matched costs. Direct field syntax, broader
backend targets, four admission-only host cases and full host language remain
open. The [algorithm contract](tests/host-ordering/algorithm/CONTRACT.md) is now
frozen with 36 preserved policy cases, 16 accessor literals and separate domain,
error and misuse controls. The development Source client and six transparent
accessors now pass the guarded first-36 cohort with 72 Reference/144 native
observations, four builds, 167 actors and 699 guards. Both requested modes
produce identical Rust. Six indexed wrappers pass 16 literals plus a Count
entry boundary through 34 Reference/68 native observations and 24 builds.
The separate controlled-provider campaign now passes all 14 domain/error histories
through 28 Reference/56 native observations. Six asymmetric scalar-role cases
pass 12 Reference/24 native observations; ten Core-admitted routing mutants
separately pass their predicted wrong witnesses. Binding/publication misuse now
passes 24 exact refusals with eight Core admissions/eight snapshots and one
separate direct-Core full-word Reference ordinary error. This gate has no Source
runtime or native observations. Broader wrong-policy and complete matched cost
gates stay open. The [fair comparison](tests/host-ordering/algorithm/COSTS.md)
keeps same-accessor and direct typed-host controls separate. Its first independent
Core admission exposed a host-read scalar-preservation precision gap. The bounded
repair now passes its model proof, eighteen focused Reference histories and
existing native scalar regressions. Fresh Source main and Core A safe Rust
qualifications pass with unchanged literals/public ABI; fresh Source-controlled
replay and complete source/agent cost accounting stay next. The
[initial component counts](RESEARCH.md#host-policy-authoring-measure-the-boundary-ceremony)
make the handwritten boundary cost visible. Evaluate generated checked scalar
projections and reusable ordinary-error handling after qualification, preserving
guards, failure distinctions and complete costs. No syntax choice is made by
that follow-up. The optional metadata addition
changes no runtime/ABI and does not itself admit Source host inputs.

### Next Surface compression work

The qualified [ordering source accounting](tests/host-ordering/algorithm/accounting/README.md)
finds a weakness: the complete Surface policy costs 529/538 tokens while the
Core primary component costs 423/427. The complete loaded scopes and paired
entries have different extra wrappers, so keep their totals distinct. This is
a disclosed development diagnostic and does not replace the preregistered
minimum 2x source and whole-agent gates.

The refutable-binding packet frozen at `a320a980c` has a published Source
implementation and finite scalar/provider qualification under S-OUTCOME-007.
The [six-arm experiment](tests/host-ordering/algorithm/ablation/README.md) then
qualifies both original36 and controlled13/common Count through real Core,
Reference and native paths. Existing module reuse and bindings combine to reduce
the root from 529/538 to 303/305 tokens, but paired complete files remain
1,541/1,558 versus Core A's 1,466/1,471. The full-scope target is not met.

With unchanged wrapper/provider/host setup, even an empty client cannot deliver
2x in this exact small cold scope. Preserve that arithmetic limit, the original
negative baseline, module migration controls and equally factored Core. Do not
hide setup or invent repeated identical clients to meet a ratio. Continue the
broader independent corpus and failure-inclusive whole-agent gates.

The bounded [checked signature-projection catalog](tests/projection-catalog/README.md)
now derives two private host-only getter signatures from fresh checked metadata;
Source still authors domains and outcomes. Frozen packet `9bdabd7ed` precedes
implementation `6ab7f9b03`. At matching source/Core tools `7856338a35`, the group
and exact-prototype forms pass the original 13 literals through 52 Reference
and 104 native observations, 373 actors and 1,545 guards. All 56 Rust outputs
were retired. No Core instruction, ABI or review-pin change is required.

The two frozen public-tool histories now pass 21 actors/125 guards at Source
`a329020d1` with actual Core build `e69828444`: stale provider-comment refusal
and whole-graph resource-mixture refusal. Broader editor/context checks remain
separate. The informed handwritten Core control and ten extra boundary histories
frozen at `ad03ecaa8` now pass the joint 115 Reference/230 native gate. Qualified
five-file accounting at `69e0ffde0` is independently recounted: group 157/159,
explicit 166/170 and Core 251/252 root; complete group 1,093/1,096 versus
Core 1,187/1,189. See the [exact scopes](tests/projection-catalog/accounting/README.md).
No local 2× or whole-agent gate passes. Continue useful composition and
necessary-context work before widening the private signature profile.
Do not extrapolate isolated declaration savings to the full policy, add hidden
setup, or relabel the predecessor negative scope. Incoming word policies,
public adapters and generated getter bodies require separate contracts and
qualification. Preserve guards, nominal identity, errors, source/provider
freshness and module authority when considering those extensions. Broader
independent corpus and failure-inclusive whole-agent gates remain open.

The [contextual literal-position extension](tests/libraries/borrowed-bytes/syntax/POSITIONS.md#qualified-normal-source-extension)
is implemented at `02756c430` and qualified against integrated Core tools/source
`9a6597e58`: 41 Source cases/58 admissions, 118 Reference/708 native Source
observations, independent manual Core controls, six admitted mutants and normal
tool/edit/zero-word export checks. All 1,090 Python tests and affected Core
conformance pass. Paired draft.77/contract88 preserves Core's existing window
ABI, native-module selection and separate private assembly authority.

The independent object-model review is complete; the staged action plan below
incorporates both reviewers' corrections. Prepare the held-out task gate in
parallel; the minimum whole-agent 2x target remains open. The separate implicit read-only
access spelling remains unselected: its 3.24% source saving is a development
diagnostic, not the main efficiency strategy.

The [acceptance preparation](authoring/acceptance/README.md) now separates cohort
registration/readiness from failure-inclusive arithmetic. Sixteen synthetic
regression groups cover unknown usage, failed attempts, zero successes, stale
declared revisions, model/family/mode reporting and exact ratio gates. No model
cohort or general three-policy object-model evaluator is delivered by that tool;
freeze actual tasks, matched libraries and independent graders before running S3.

### Value-use contracts and call transport

The [joint object-model study](../docs/research/value-use-and-call-transport.md) separates data-type inference, semantic use and
physical transport. It corrects the blanket Rust/cross-package premise and
keeps strict linearity, capability-governed use and current copyable values as
controlled alternatives. No new default or production grammar is selected.
The first [read/identity/capture controls](../docs/research/read-contract-controls.md)
now pass 45 frozen baseline and six separately frozen post-model comparisons,
with thirteen targeted fault witnesses. This is an independent finite model,
not Surface admission or a native connector. The subsequent
[pin/place and exact-duty models](../docs/research/pinning-and-duty-controls.md)
pass 97 and 69 checkpoints respectively, preserving original and post-model
groups. Their object-based handle/loan rules do not loosen current Core
owner-slot checks or select all-scalar linearity. Next map these obligations to
existing supported Source/Core contracts and qualify actual backend observations
before adopting any missing rules.
Preserve Core `val`/marked copies, Surface scalar/copyable-outcome snapshots and
read-only/view permissions. Ordinary unmarked Core word formals retain their
declared per-exit write-back/occupancy; they are not universally snapshots.
Task-cost and repair evidence informs new defaults; an explicit owner policy decision
precedes compatibility changes. Exact duty discharge concerns represented exits,
not eventual release under nontermination or process death.
Take transfers an existing obligation without duplicating it; specified transfer,
lifecycle and cleanup effects remain. Stable reading is not a physical no-copy
guarantee, and Reference/native equivalence remains a qualification obligation
under matched declared observation/profile contracts, not a new theorem.
Reuse current `view`/`edit`/`take` contracts where appropriate; do not add a
register/memory annotation merely to serve backend placement.

| Phase | Surface action | Exit / falsifier |
| --- | --- | --- |
| S1 | Freeze identity/capture, shallow/deep observation, callback mutation, pinned-place and linear-duty cases | Independent values, accepted/refused sets, lifecycle traces and ignored-result checks; preserve SSH and every resource profile |
| S2 | Lower one justified candidate through existing Core facts | Same declared semantics and outcomes; an optimizer miss supplies checked baseline code, not a different source meaning |
| S3/G2 | Compare strict/capability/current controls and complete Surface/Core tasks separately | Cold/reuse teaching, setup, contexts, edits, repairs and validation; both minimum ratios at most 0.50 plus registered success criteria |
| S4/G3 | Publish required inferred boundary promises and track semantic versus optional dependencies | Recheck required promises; drop/revalidate stale optional facts and retain checked baseline code; optional fact loss cannot alter source admission |
| S5 | Qualify opaque callbacks, loans, async operation custody and real adapters incrementally | Cancellation request, quiescence, target completion and buffer reuse remain distinct; exact authority and outcome histories |
| S6 | Compare layouts, carriers and shared bodies within qualified profiles | Matched complete clients and useful native/compile/retained-root costs; no mandatory runtime or new source ABI class |

Required promises may be explicit, or inferred locally then published/pinned
and checked on every body change. Keep semantic copy/discard/settlement facts
distinct from physical bit movement. Type capabilities and effects can constrain
operation typing even though ABI/profitability never determine it. Do not promise
one forward/backward pass solves arbitrary inference.
Required private mode inference follows semantic body constraints; optional
optimizer success must not decide acceptance. A caller using body-derived
optimization facts still needs invalidation after those facts change, even when
the public API fingerprint stays identical.
Core's current ScalarInputs.checkCalls/preserves body-derived admission is an
existing closed-graph mechanism. Inventory its required promises/recheck
dependencies before introducing separately checked callers; do not mislabel it
as optional native optimization or a current defect.

A read permission is not automatically a snapshot or a temporal freeze. Compare
the exact object/place and interval, valid origins, shallow representation and
access through indirections. Preserve callbacks, address observations, atomic/
volatile accesses, preflight, ordinary errors, Faults, payload guards and partial
effects. Nominal nonmovability versus per-state/place pinning remains open.
Keep policy-choice comparisons distinct from equivalent-contract optimization:
rejecting an old callback or changing what a read observes changes semantics.

The optional acceptance accountant is currently the fixed Surface/direct-Core
pair, not a general three-policy evaluator; future policy and cold/reuse arms
need separate identities. Qualify capabilities and independent graders before
registering the held-out cohort. A finite abstract solver replay or shorter
isolated source form closes neither S3 nor the whole-agent target.

The [Core companion plan](../core/design/value-transport-plan.md) inventories existing promotion before adding passes.
Any new flow-sensitive extension needs a useful current-Core opportunity and
justified total cost, not more facts alone. Full application parity/deployment
stays S7/G6; actual grammar, semantic or ABI adoption still requires both specs
and the shared compatibility contracts to be reviewed.

Declared foreign/representation and explicit target-profile contracts remain
semantic inputs, distinct from inferred ABI classification or profitability.

### Historical normal-byte and spelling checkpoint

The [bounded normal read-only byte connector](tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md)
is qualified: tools `2473887e`, host `e69add1c`, runtime `085c377b` and declaration
neighbors `bd8e157e` retain separate clean receivers using Core tools `5508eec4`.
Normal runtime passes 46 original/edited artifacts and 9,266 Reference / 28,734
native observations. All 1,072 Python tests and affected Core conformance pass.
Draft.74/contract85 adds Surface admission over unchanged Core semantics.
Finish reader/site checks, publish focused commits and continue after publication.

Next S4 research should reduce required syntax without weakening checked access.
Independently freeze controls for (a) deriving read-only access from an explicit
builtin `Bytes` annotation and (b) interpreting literal window positions without
accidentally borrowing another operand's nominal application domain. Keep current
explicit forms accepted, declared type identities intact and private-parameter
inference separate. These are unselected hypotheses: require cost comparisons,
independent refusal tests and full Source/Core/native execution before changing
the language. The first [read-only spelling comparison](tests/libraries/borrowed-bytes/syntax/README.md)
saves only 12/370 source tokens (3.24%) across eight reused clients. Its sixteen
current-admission checks pass, but the compact candidate is unimplemented. Keep
this as a small ergonomic option; it cannot carry the whole-agent target. No whole-agent token or runtime-size gain follows from this release.

### Historical private candidate and prerequisites

The following checkpoints retain their original pins and evidence. Their closed
normal defaults describe those revisions, not the qualified current connector.

The explicit private Source profile now qualifies at receiver `dff3f2cf` with
Core tools `dc3324d2`: 48 candidate artifacts, fifteen exact Source refusals,
48 unchanged legacy products, 99 Core admissions and 216 Reference / 1,296
guarded native observations. All 1,047 prior Python tests and four new evidence
groups pass. See the [candidate contract and receipts](tests/libraries/borrowed-bytes/admission/CANDIDATE.md).
Normal tools still select the closed profile. Next independently freeze and
qualify actual normal tools, provider-bound edits, dependency revisions,
unsupported targets, host aliases/publication and exact grants before activation.

The closed normal-byte baseline is published at `77c42238`. A new independent
window/error-payload regression found and repaired an internal lowering gap:
before-entry refusal cannot supply the provider's ordinary `Err` words. Private
adapter `3b2c9775`, clean receiver `0054bab2` and Core tools `dc3324d2` now pass
225 Reference / 1,350 native observations, plus 18/108 observations detecting two
admitted wrong translations. Invalid payloads still trap when ignored. All 1,037
existing Python tests and four new evidence groups pass. See the
[frozen controls and complete receipts](tests/libraries/borrowed-bytes/window-outcomes/README.md).
No normal byte loader, Core implementation, ABI or grant changes follow.

Next freeze the normal candidate's source/API/module/edit/host expectations.
Resolve declaration identity before builtin `Bytes`; existing domains and sums
with that spelling must retain their behavior. Source feature availability and
explicit provider binding are separate decisions: a read-only input need not
select an unused provider, while a Core prototype still requires checked binding.
Keep raw controls and the historical internal profile distinct. Qualify normal
tools, imported graphs, output publication and exact grants before publication.

### Qualified bounded named word-library admission

The [normal word bridge](tests/libraries/multi-output/admission/CANDIDATE.md)
now passes its independent behavior gates. Source `968b73c7` / Core tools
`76574402` qualify 916 artifacts, 1,092 admissions, 13,696 Reference / 41,088
native observations and all 9,098 commands. Separate actual tools/freshness,
exact host authority and malformed-declaration/legacy gates retain their own
pins and complete corruption-checked reports. Original control freezes and the
576 deferred wide raw-Source cases are intact. The loader change is bounded to
private explicit named `Ok`/`Err` results with zero to three scalar fields per
exit, through existing callable word transport; Core implementation is unchanged.

Paired draft.73/contract84 and both generated readers are composed. All 1,027
Python tests, affected Core conformance and paired/documentation browser checks
pass at their historical pins. The word release is published at `848a8801`. GitHub issue reconciliation remains
separate until actual issue/PR text arrives through authorized access or relay.
Historical closed-profile refusals belong to their recorded old pins.

Next freeze a distinct normal borrowed-byte admission contract around the
[qualified internal byte caller](tests/libraries/borrowed-bytes/PLAN.md).
Define root/window validity, synchronous borrow/no retention, aliasing,
empty/overflowing ranges, ordinary outcomes/Fault/publication and exact foreign
authority before enabling a loader. Preserve word/owner and standalone profiles,
then qualify actual normal tools, edits and full Source → Core → output cases.
Do not infer byte authority from passing word results or the historical AV1 run.

Whole-agent minimum 2× and improvement beyond it remain active goals. The source
ratio and unchanged kernel artifacts do not meet that gate. Charge setup, context,
provider/glue, repair and independent verification; compare the strongest equivalent
Core control. Broader byte views, richer host/resource/concurrency and complete
application-size/performance comparisons retain their own acceptance gates.

### Published bounded normal cleanup-loop release

The [normal loop qualification](tests/resources/failure-scope/loops/admission/README.md)
now passes the frozen runtime, public-tool, revision/grant and artifact gates.
All 941 Python tests and the paired draft.72/contract83 checks pass. Fresh
standalone/callable/Core and reader/site gates pass; the focused history is
published at `1a3d560d`. The [Surface acceptance review](tests/resources/failure-scope/loops/admission/README.md#acceptance-review)
maps every condition in issue #21 to that landed release and reruns its four
retained-evidence test groups. This closes the bounded acceptance review without
relabeling historical runtime receipts as current-Core execution.
Imported marked loops, public resources, pending duties and private operation
units stay outside this slice. Unchanged 16,336-byte ELF files establish no
complete deployment gain. Source/compiler/runtime pins remain in the receipts.

The following byte/cost studies are retained completed experiments. Normal
borrowed-byte admission and whole-agent efficiency remain
separate outcomes after the bounded word release; no paid cohort is currently running.

### Actual byte-library caller qualified; reduce measured setup costs

The opt-in [byte library profile](tests/libraries/borrowed-bytes/PLAN.md) now
preserves one read-only root, call-local half-open windows and named scalar
outcomes. Its Source/Core/Reference/native matrix passes 26,934/81,018
observations, with 432 guarded windows; host alias/publication adds 126 native
controls. Six admitted translation mistakes are detected in 72/432 independent
correct/mutant observations. The invalid-kind provider separately checks that an
ignored field still satisfies its Source domain, including after Core C79's new
discard spelling. These are bounded experiments, not normal byte admission.

The [actual packet receiver](tests/libraries/borrowed-bytes/av1/packet/README.md)
then passes 432 histories across 18 original inputs, both read sizes/seek modes,
stock/Core/Source and two FFmpeg8.1.1 distributions. All 288 complete checked
records match stock byte for byte, including packet metadata. Counters verify
7,600 Source header calls. FFmpeg still owns its packet loop, storage and I/O.
Retain the original raw oracle and these exact tool/source pins; no native proof,
new normal syntax, whole-agent minimum or deployment win follows.

The [matched uninstrumented header study](tests/libraries/borrowed-bytes/av1/costs/README.md)
now qualifies 30,667 Reference / 123,032 native observations before recording
21 artifacts, 21 complete compile runs and 126 runtime samples. All six Surface
forms match the equally guarded Core control's O2 complete artifact sizes;
O0 Surface text is larger. Warm compilation takes 224–261 ms versus 147 ms.
The 79-token client compares with 160/162 Core tokens, but normalizing an
incidental import path leaves 150, a ratio of 0.527. Charging the common parser
leaves about 8–9% fewer source tokens. Neither that result nor overlapping runtime
samples meets the whole-agent/source acceptance gates.

The internal [bounded export group](tests/libraries/borrowed-bytes/av1/batch/README.md)
now qualifies all 30 original clients and 78,858 fresh native header observations.
Its complete five-export comparison retains 36 groups / 864 commands: summed
command medians improve 24.6–28.1%, with one fresh provider query on both sides
and unchanged generated C and artifact sizes. No persistent cache is introduced.
This is a bounded internal improvement, not a public-byte or whole-agent result.

The [public pure export tool](tests/export-groups/README.md) is now admitted
through the existing checker: 16 unchanged original products, 76 Reference /
228 native observations, 16 actual refusal commands and 900 full units. It
supports scalar/copyable values and bounded modules; providers, owners,
operations and bytes remain excluded. The repaired real launcher also works
outside the repository with spaced paths.

Public command and matched backend studies are now retained in
[export costs](tests/export-groups/COSTS.md) and
[backend costs](tests/export-groups/BACKEND_COSTS.md). Their small, mixed complete
workflow gains do not establish a whole-agent improvement. Later provider
support must bind
dependency snapshots across all phases; a fresh query alone does not prevent a
later change. Compare raw-value/FFmpeg
bridges separately: the equal pointer-export study does not yet measure that
boundary. The current Source outcome adds a tag to the raw three-word Core
header. Core's new `_` cannot erase a Source payload guard merely because a
pattern ignores its value. Complete the other structured
arity pairs and public-tool/module refusal gates before any normal admission;
review both specifications and shared contracts deliberately. The loop
terminal-sharing experiment and its normal admission qualification
and paired release checks are now complete. The arity gap above is next.

Core C80's new `stage results` can shorten a matched direct-Core control. Recount
that stronger control before future token claims; preserve the earlier C79
measurements at their original source/tool pins. Staging scalars does not roll
back mutable-input writes or remove any Surface domain check.

One later S4 representation experiment can ask whether `Span=2..INT_MAX` leaves
an explicit physical encoding for Header.Err in a spare span value, reducing
the extra tag word. Keep it behind a separate representation/ABI profile, check
the selected words before encoding, preserve trap nonpublication and Source
fingerprints, and compare complete costs. This is a hypothesis, not a new
canonical layout, source spelling or binary-size result.

### Approved execution order after the Bend study

The owner approved applying the [Bend findings](../docs/research/bend-2-source-study.md)
to both layer plans. Core's execution priorities belong in [its plan](../core/PLAN.md);
Surface follows the sequence below. Preserve existing S1–S7/G0–G6 contracts and
the minimum 2x whole-agent gate; no new backend or mandatory runtime is selected.

| Order | Deliverable | Exit evidence |
| --- | --- | --- |
| First | Freeze the remaining failure-scope histories, then implement the isolated `keep`/`replace` experiment | Distinct malformed finalizer errors and explicit `return Err(e)`; exact call-edge custody; normal loader closed; unchanged legacy behavior |
| Alongside it | Add an obligation report for this slice using existing VC/SF/RP IDs | Statement and specification dependencies, exact evidence scope, unsupported/missing cases and assumptions remain visible; deleting or weakening an obligation cannot silently pass |
| Before syntax admission | Execute Surface → admitted Core → scripted Reference/native comparison | Both policies, inline/shared calls, actual errors/traps/events, refusal and malformed-provider controls; companion spec review before normal CLI admission |
| Then | Measure complete authoring and edit-to-result cost | Client/bindings/context/tool/repair tokens, cold/warm compiler phase CPU/RSS, runtime roots and full-call behavior; minimum ratios at most 0.50, with continued improvement |
| Next bounded proof step | Validate one lowering rule against its intended statement and both ownership exits | Translation evidence identifies its assumptions; proof-only changes preserve the selected native artifact; no proof runtime in deployment |
| Later | Broader resources, richer layouts and optional pure fork/join trials | Independent RP-family and protocol tests; refusal/partial-effect/alias behavior preserved; full deployment, skew and fallback costs justify expansion |

The normal standalone gate is now qualified in draft.70 / contract72 at
`2d304fab`: 108 public tool commands, 945 native/315 Reference observations for
the original histories and 651/217 for the additional source forms. Both public
emission strategies and the separate provider snapshots pass. The
[normal receipts](../docs/spec/results/failure-scopes/tools.json) preserve scope
and source provenance. Imported markers, general async cleanup and resource-aware
editing remain outside this connector.

The [complete cost inventory](tests/resources/failure-scope/COSTS.md) gives about
2.09–2.18x comment-free client compression, but only about 9–10% fewer tokens
when all common fixture source is charged. Actual agent retrieval/edit cost and
complete agent outcomes remain unmeasured; the whole-agent minimum is open.
The warm [provider-query/object study](bench/README.md) extends earlier query
measurements while retaining cold-build/disk tradeoffs and the interpreted default.

The [provider-bound edit experiment](tests/editing/provider-snapshot/README.md)
now passes eight real Core source-closure controls and 48 Reference/144 native
before/after observations. Private body changes, unused imports and retargeted
dependencies invalidate stale edits even with identical public declarations.
The internal writer reuses the existing single-file atomic publication.
The provider-bound editor is now qualified through the normal command and paired
tooling note, including imported-source/concurrency and physical-file holdouts.
The [complete warm workflow](authoring/provider-edits/COMPILED.md#qualified-warm-result)
is about 2.40× faster with explicit compiled queries; interpreted/full checked
defaults remain. Same-snapshot selected context stays internal/default off:
its first [complete disclosure screen](authoring/provider-edits/CONTEXT.md#first-screen-keep-the-public-format-unchanged)
costs about 5% more. No source identity
can substitute for behavior tests or make unrelated writers transactional.

The isolated [private-module failure-scope profile](tests/resources/failure-scope/modules/README.md)
now qualifies both policies and emitters plus a manual Core control: 147 Reference /
441 native observations, with separate admitted wrong-policy controls at 4/12.
Canonical linking precedes existing scope expansion and ordinary custody recheck.
Private finalizers, nominal contracts, all-source hygiene, caller custody,
source maps, budgets and stale/retarget refusals remain checked. Normal imported
markers were closed in `a6db753b`. Paired `5616ea4a` now admits the bounded
private-module profile at contract78: normal CLI preserves 147/441 observations, provider-bound
root edits pass 8/24, and the tool/provider matrices pass 72/87 results. Core's
independent aliased-relay packet also passes locally without changing its
sources or raw physical histories. See [the checkpoint](STATE.md) for exact pins.
The local merge preserves both readers and the 641-entry source lock. Fresh
broad Core conformance also passes; retain its separate source pin. Complete
reusable-library/task costs remain unmeasured. This extends S2 coverage; it is
not a new Core instruction or a token claim. Broader resource, concurrency and
host profiles remain separate.

The next [retained-owner loop experiment](tests/resources/failure-scope/loops/PROPOSAL.md)
now qualifies the internal standalone probe: 80 Reference/240 native original
histories, 16/48 malformed-error holdouts and a detected admitted break mutation
at 4/12. Normal marked-function loops remain refused. The
[matched cost inventory](tests/resources/failure-scope/loops/COSTS.md) retains a
16–32-byte O2 text regression in the main loop entries against explicit Surface
cleanup, despite smaller generated C. The next
[frozen terminal-sharing experiment](tests/resources/failure-scope/loops/terminal-sharing/PLAN.md)
tests a typed same-tail-to-break rewrite with five independent holdouts. Keep it
opt-in, preserve evaluation order/origins and repeat complete ordinary checking.
Do not substitute smaller intermediate code for measured native improvement.

Public pure export groups and optional named bundles now preserve the independent
single-export controls. The [matched backend study](tests/export-groups/BACKEND_COSTS.md)
uses the same Source completion contract and one-library goal: 72 groups / 360
commands show smaller C-export cost, but only 1.3–7.1% median paired full-workflow
reductions with mixed directions and unchanged library sizes. Source setup and
Clang dominate. Further compilation-unit sharing is a research lead requiring
actual public ABI and independent behavior checks; no new Core backend is
selected. Keep the existing frozen loop-terminal experiment moving in parallel
with these cost findings, without making a whole-agent or deployment claim.

Next attack those total costs with matched closed-interface retrieval and one
small interval-fact translation pilot. Preserve foreign/output guards and use
bounds only after validation; freeze overflow, mutation and resource-trap controls
before guard sharing. The current O2 Surface fixture still has 160 more text
bytes than its manual Core counterpart. This is an investigation target, not an
implemented optimization or a production deployment comparison.

Core's incoming draft.66 adds static procedure bindings and declaration-query
`methodBindings`. Evaluate them as a library reuse tool for the repeated
provider/adapter part of Surface authoring, with no mandatory dynamic dispatch.
This is a follow-up investigation: a method's word signature supplies neither
Surface numeric domains nor a cleanup error policy. Preserve both custody exits,
selected binding dependencies and provider guards in any closed summary/cache;
qualify the resulting Surface connector before advertising new source features.

The output-placement experiment now has an independently reviewed repair for
ignored-payload slot-budget regressions. It remains opt-in; see the
[boundary and cleanup evidence](tests/temporary-words/slot-budget/README.md).
The [actual-Core word-custody lemmas](tests/temporary-words/PROOF.md) establish
one bounded primitive relationship under explicit slot assumptions; they do
not prove Python lowering or native refinement. Lazy-local timings were mixed,
so shorter intermediate output is not the promotion criterion.

The [complete public provider-query command screen](bench/README.md) extends the
earlier declaration-query study to scalar/owner clients and native object stages,
including Lake refresh, source checking, emission and the native object stages.
Both existing engines return identical declarations/Core/C without caching
provider facts. Preserve the existing interpreted default and explicit compiled
option: the earlier study's first-build and disk costs still apply. Further
engine proposals must distinguish warm reuse from first compilation and reject
failed refreshes.
The separate terminal-drop screen and broader closed-interface authoring work
remain open; neither timing nor fixture compression closes the whole-agent gate.

The additional finalizer matrix crosses `keep`/`replace`, primary `Err(0)`/`Err(2)`
and older cleanup success/refusal. A consuming inner finalizer returning `Err(5)`
outside Code 0..4 must trap after consuming once, then settle the older owner
exactly once. Keep-policy discard never bypasses that guard. Positive explicit
failure returns must receive the same ordered cleanup as statement propagation.

Compiler optimizations must preserve the observable failure path as well as
successful values. Include earlier writes, denied allocations, empty views,
returned-owner refusals and cleanup. Improve the phase actually dominating total
latency; a check-only win is not automatically a full compile-time win. Runtime
representation limits must be enforced or represented by explicit outcomes.

The first scalar implementation checkpoint now has independent behavior and native integration evidence. Keep implemented scope and remaining work distinct:

| Area | State | What that means |
| --- | --- | --- |
| Plan, candidate grammar and paired browser specifications | Published | Concrete rules/examples can be reviewed; syntax remains experimental |
| Semantic baseline, S1 | Scalar, pure-module and bounded two-owner corpora verified; broader coverage in progress | Independent scalar oracles plus a bounded synchronous resource Core/model/native corpus; broader resource/concurrency coverage remains incomplete |
| Surface checker and automatic lowering, S2 | Scalar and opaque-owner paths implemented | Actual Surface source emits admitted Core and native output; host/traversal and broader language paths remain open |
| Agent efficiency, S3 | Public generation and repair pilots measured; held-out acceptance and aggregate gate open | The corrected generation cohort used 18,743 Surface versus 32,098 Core provider tokens; repair used 20,574 versus 19,452, a Surface loss. Eight shared forwarding clients reach about 2.15x in a narrower source comparison. Continue beyond local wins, including failures, teaching and tool/context costs |
| Broad resources, concurrency and application parity | Staged future work | Existing Core profiles/models are useful foundations, not completed Surface integration |

The first path is executable through `./surface/vive`, with 391 independent input cases passing Core admission/reference and native `-O0`/`-O2`, plus source-edit, public-CLI and deliberately broken guard/comparison controls. The [report](../docs/spec/results/surface-scalar.json) retains exact inputs, Git provenance, toolchains and timings. Continue broader S1 coverage and prepare the host/traversal and richer-value S2 slices; neither all of S1 nor all of S2 is complete. No token-efficiency or deployment-size win is claimed.

The owner approved this sequence and explicitly requires [independent behavior and full-flow integration tests](TESTING.md). Every supported slice must run real Surface source through generated, admitted Core and native output against independent expectations. [STATE.md](STATE.md) documents crash recovery; `PROGRESS.json` retains the resumable implementation checkpoint.

The [source probe](authoring/README.md) supplies the next decision input: declaration overhead dominates some tiny kernels, while branches/helpers have larger savings. Private parameter inference and selective API retrieval are implemented. Revision-checked body edits now have independent crash/concurrency/native controls; their six-task format replay saves about 6.6% on counted context/request/reply tokens, with whole-agent cost still unmeasured. Optional shared procedures reduce emitted source but did not shrink complete test executables, so inline remains the default. Scalar Result constructors, identical-contract forwarding, copyable locals and exhaustive matching are implemented. Named outcomes now carry zero to three scalar payloads, preserving both ordinary error causes. The independently frozen [structured-outcome matrix](tests/structured/README.md) and [resource-exit controls](tests/resources/README.md#early-returns-and-modeled-traps) have reference/native evidence. The opaque-owner connector now lowers actual Surface clients and matches the original thirteen-case control; generated cleanup covers modeled Surface traps only. The checked declaration query and bounded binding validator now pass their independent fixtures. Exact-error `?`, explicit checked word-library calls, selected one-owner finalizers and private copyable outcome parameters are implemented. Reusable policy helpers preserve caller values and both ordinary error causes; next measure their complete authoring cost and freeze the next resource transition contract. Preserve ordinary errors, modeled traps, both cleanup-error payloads and every custody obligation. Optional module/declaration forms remain an authoring experiment, with nominal distinctions and explicit public boundaries intact. None of these experiments may redefine the minimum gate around the current result.

### Active operation-composition step

Private forwarding, flat continuations and bounded nested continuations now
use the normal CLI. [D58/C57 qualification](tests/operations/settlement/nested/source/integration/ADMISSION.md)
at matching `345647e9` preserves seven public source cases, all legacy boundaries,
79 Reference/483 native observations, and 124/128 policy controls. Named fields
have canonical semantic order; bare return lists remain membership. All calls
resolve within one explicitly checked provider. Historical positional/header
probes remain controls, not additional public language rules.

Fresh provider edits/repairs and forced exits preserve complete custody and
explicit policies. The [admission review](tests/operations/settlement/nested/source/integration/REVIEW.md)
repaired syntax/budget/context gaps. The [stale-unit counterexample](tests/operations/settlement/nested/source/integration/PROVIDER-ORDER.md)
remains relevant: query and regenerate after provider edits; type-correct old
output does not certify unchanged meaning. Recorded scoped source factors are
2.24x, 1.81x, 2.16x and 2.10x against the same concise Core controls. The explicit
form still misses the floor; common context greatly reduces savings. These are
older source measurements, not a new whole-agent result from this qualification.

The staged useful client is qualified in both hand-Core and generated
Surface-unit forms. Matching tools at `3ac27ee9` preserve its eight Reference/48
native observations and 16/48 policy observations, plus all eleven D58 nested
receivers. The next lexical client has explicit incoming roles and distinct
branch handling. Preserve every
refusal, source map, private boundary, allocation denial, full-width generation
and wrong-policy control while extending it. Complete staged accounting now
shows a 3.8% source loss once the retained Core glue is counted. An
[internal lexical plan](tests/operations/whole_read/lexical/README.md) removes
the three units and qualifies explicit extra incoming roles plus separate static
handlers at `3ae896b7`. Two isolated parsed selector sources now qualify at
`8f295bcf`: terminal handler forwarding and full explicit exits produce identical
Core and pass 320 Reference/960 native observations each. Public source still
refuses them. Actual provider edits now add 280 Reference/840 native observations
and two source refusals. Complete accounting finds only about 6% source savings
after adapters/handlers, about 3% with equal selected context; full resolved
context retrieval costs more. The colocated direct entry is now qualified with
a concise fixed-zero Core control: each route passes 320 Reference/960 native
observations. Selector/client cost is 72/191 tokens (2.65x); complete source
savings remain about 9.4%, equal selected context about 4%. Next compare lossless
checked-context encodings with equal Core treatment and schema costs, then
broader checked handler composition. The first recursive-row screen now saves
23–25% of declaration context and 33% of expanded resolved context, including
schema guidance; equal treatment still leaves only about 4.6% complete savings.
It remains offline because agent comprehension is unmeasured. Next review
lexical module admission and broader checked composition instead of treating
serialization alone as the route to the minimum. Declared-name inference remains deferred;
no new public grammar or whole-agent efficiency result is established.

In parallel, the [complete operation holdout](../docs/research/operation-composition.md)
preserves the useful client's four resource outcomes. Actual normal CLI refusals
separate missing later inputs from unequal outer live frames; the original
single-source forms remain unsupported. The staged drivers and Core's independent
four-handler control execute those outcomes without merging live obligations.
Later acknowledgements remain explicit inputs, and distinct frames stay on
separate paths until handlers make them compatible. Evaluate lexical operation
statements against that qualified control before introducing stored alternatives.
Include every wrapper, handler and context item in the next cost comparison.
No stored anchored sum, implicit pending finalizer, parallel Surface syntax or
physical quiescence is granted. Continue beyond local 2x wins; paid authoring
trials remain stopped.

### Resource connector sequence

1. **Read checked contracts.** Consume the Core-owned query through a thin Surface adapter. Compare its visible procedures, nominal types, formal order, entry/exit occupancy and declared loan sources against independent fixtures. Reject unsupported shapes explicitly. Reading a contract grants no host execution authority.
2. **Bind one bounded policy.** Select an existing checked library and a synchronous finalizer that consumes on both ordinary exits. Keep acquisition/refusal and operation errors explicit. A retained refusal requires an explicit recovery path; it cannot be silently treated as completed cleanup. Do not implement a cursor-specific compiler shortcut or duplicate Core custody analysis.
3. **Generate and compare.** Freeze Surface examples and their expected outcomes before lowering. Run the complete public Surface → admitted Core → reference/native path against the already-frozen control behavior. Test changed payloads, altered provider declarations, private representation access, early returns and traps with untouched outputs. Count the adapter/library/setup costs in later efficiency comparisons.
4. **Widen with evidence.** Add nested owners, transfers, retained refusals, partial construction and cancellation only with corresponding contracts and independent witnesses. The first synchronous slice does not stand for all 24 resource profiles or establish eventual remote completion.

The [interface guide](CORE_INTERFACE.md#checked-resource-declaration-query) defines the next adapter boundary. The paired-reference writer retains final shared spec composition; implementation evidence and a planned interface are distinct from an integrated public language rule.

Exact-error scalar Result propagation, the checked word-library boundary and one-owner source lowering now have independent integration evidence. The original thirteen-case control remains the oracle for generated modeled-trap cleanup and the private outcome-helper refactor. Broader transition/loan/cancellation profiles still need separate admission and behavior contracts.

### First executable checkpoint

Use [the bounded sum example](spec/SPEC.md#a-complete-source-example), stored in `surface/spec/examples/sum.vive`, as the initial integration target, with independently authored branch/call variants to prevent a fixture-specific translation. The implementation must:

1. Parse the admitted S0 subset into source-mapped syntax; resolve names and declared domains; check local inference, calls, branches/loops and results. Explicitly reject unsupported constructs. Choose and record a small implementation approach at the start of this work without treating it as a permanent backend decision.
2. Preserve input, intermediate-operation and result contracts when lowering to Core's physical words. Insert the necessary guards; never silently replace checked domain arithmetic with wrapping arithmetic. Cover zero, boundaries, invalid inputs, narrowing and intermediate failures with an independent oracle.
3. Emit reproducible Core source, run its actual public checking/admission path, and compare execution with the independent expected results. Retain the generated program and source mapping. Exercise native output for the admitted path and state the compiler/host trust boundary.
4. Return stable, bounded diagnostics with original source spans and a compact public contract summary. Keep the text frontend and future structured edits on the same semantic checker so they cannot drift into different languages.
5. Demonstrate a source edit changing the result and the generated program, plus invalid edits rejected for the right reason. Record toolchain/source pins, check/compile time and required artifact bytes. A passing grammar probe or manually edited Core fixture does not meet this checkpoint.

The first path does not need signed, exact or floating lowering, generic resource admission, a public CLI migration or an alternative execution runtime. Those remain explicit unsupported capabilities until separately admitted. Preserve the root numeric prototype and Core entrypoints. Define the required slice rather than silently changing S0's broader semantics to fit its implementation.

### What to build, test or defer

| Candidate | Priority and prerequisite | Keep it only if |
| --- | --- | --- |
| Domain/local inference, compact contracts and useful diagnostics | Scalar-0 implemented; expand through independent cases | They preserve observable arithmetic and give deterministic, bounded feedback |
| Revision-checked typed edits, experiment A | Pilot after ordinary source works; reuse the same checker | Full task tokens or repair cost improve without reduced acceptance; schemas, handles and tool calls are counted |
| Outcome forwarding and admitted cleanup, experiment B | Test when matching outcomes/custody are executable | Repeated plumbing shrinks while every refusal, cancellation and pending owner remains explicit in the contract |
| Inferred dependency edges, experiment C | Defer until simpler source/edits have measured costs | Ambiguity rejects cleanly and savings survive teaching/context/diagnostics; otherwise retain ordinary bindings |
| Descriptor sharing and selective specialization | S6 joint experiment after a real retained-code inventory and Core coordination | Complete deployments improve under matched behavior, runtime and compiler budgets; equivalent Rust sharing is a control |
| Translation validation of optimization steps | Research candidate; first use independent source/Core tests | It checks a precisely scoped transformation at acceptable cost; bounded or unsupported results are never reported as general proofs |
| Checked operation obligations from the [Nuclei source study](../docs/research/async-operation-contracts.md) | S1 contract histories, then S5 after current S2 collection bindings; S6 runtime trials separately | Cancellation, task termination, target completion and identity retirement stay distinct; real adapter tests validate the contract and pure kernels retain no scheduler dependency |
| New assembler/ISA, mandatory VM or unrestricted synthesis | Park outside the implementation critical path | A concrete measured bottleneck survives simpler alternatives and the total dependency/startup/execution cost is justified |

Run one baseline and one bounded alternative at a time. Predeclare its tasks, budget, correctness guardrails and decision metric. A useful negative result retires a mechanism; inconclusive results stay experimental. Research should answer a specific implementation uncertainty rather than keep adding prerequisites to the first compiler.

## Product objective

Make it cheaper and more reliable for an agent to produce, test, change and maintain correct software. Optimize the whole task: interface retrieval, generation, checking, diagnostics, repair, compilation, deployment and useful execution. Human source readability is secondary to measured agent success; documentation and inspection tools must remain readable. Intentional obfuscation is not a goal.

Measure these costs separately rather than hiding tradeoffs in one score:

- First-attempt parsing, semantic checking and independent-test success; eventual task success and repair rounds.
- Total model tokens, including teaching material, retrieved context, tool schemas, diagnostics and patches; observable reasoning usage where available.
- Cold and incremental check/compile/link latency, total CPU and peak memory.
- Complete installed and transferred deployment bytes, startup, peak memory, useful-work throughput and tail latency.

The long-term workload tracks include Rust-style systems/services, C++-style native/layout-sensitive work, Python-style scripting/data/library integration and Mojo-style CPU/GPU workloads. They require separate capability and accuracy comparisons. They are an ambition, not supported-platform or ecosystem-parity claims.

The ultimate application gate is feature-equivalent DefraDB with a smaller complete deployment and competitive performance. Preserve independent Go/Rust integration, FFI, migration, mixed-node and recovery tests. Partial ports are useful milestones but do not establish full parity.

## At least 2x token efficiency, with continued improvement

The owner requires **at least 2x token efficiency** versus equivalent direct Core authoring: **Surface/Core tokens at most 0.50** for matched source and complete agent tasks. This is a minimum acceptance gate, not a stopping point. Continue reducing successful-task cost beyond it, including the failure-inclusive accounting in the token protocol. Measure both under the [token protocol](TOKENS.md), including teaching/API context, tool output and repair. This is a target, not a measured result or an automatic claim against other languages. Preserve the existing separate established-language comparisons.

Remove repeated labels, instruction temporaries, private slot partitions, routine state annotations, cleanup-edge boilerplate and capture plumbing through inference and elaboration. Retain explicit reusable contracts where they carry necessary meaning. Audit each feature's task benefit, canonical form, compiler/runtime cost and diagnostic/context burden. Do not trade away guarantees, omit independent tests, inflate the Core baseline or hide work in uncounted adapters to reach the target.

The [syntax lessons](SYNTAX.md) identify boundary access modes, direct outcome alternatives, scoped task observations and compositional values as leading mechanisms to test. The [feature ledger](FEATURES.md) prevents recovered guarantees from being lost during simplification.

The [authoring and deployment experiments](../docs/research/agent-authoring-and-deployment.md) propose concrete alternatives beyond conventional source spelling and connect contract preservation to code sharing. Their prior-art review, bounded experiments and rejection criteria inform S2/S3 and S6; they introduce no new frozen syntax, Core implementation or measured savings.

## Realistic path from the master findings

The [47 master advantages](../docs/vive/MASTER_PROS.md), [44 master limitations](../docs/vive/MASTER_CONS.md) and [91 dispositions](../docs/vive/design-coverage.md) remain the canonical research records. The following groups prioritize their mechanisms for Surface; they do not replace those catalogues, count documentation as implementation or promise every advantage simultaneously.

Our strongest candidate is a language and compiler interface that lets an agent state a small amount of intent, retrieve the exact relevant contract, and receive a precise checked result. The compiler reconstructs routine details while preserving explicit outcomes and responsibilities. Success means independently correct delivered work at lower total token/time cost, with competitive compilation and complete-deployment performance. Worldwide leadership requires comparative evidence across workload families and models.

| Delivery opportunity | Master findings carried forward | Realistic capability and remaining boundary |
| --- | --- | --- |
| Compact statically checked values | PRO-002, PRO-003, PRO-016, PRO-017, PRO-022, PRO-027, PRO-035, PRO-038; CON-006, CON-013, CON-015, CON-018, CON-034, CON-043 | Local domain/type inference, records, closed outcomes, exhaustive matching and explicit absence are credible engineering goals. Keep public facts closed and arithmetic consistent. Unbounded inference, implicit coercion and arbitrary runtime numeric defaults are not needed. The scalar-0 checker covers bounded numeric domains and Bool; richer values remain unimplemented. |
| Small agent context and reliable edits | PRO-018, PRO-024, PRO-043, PRO-047; CON-003, CON-007, CON-011, CON-024, CON-025, CON-026, CON-044 | Retrieve dependency-scoped API summaries; use stable symbols, versioned edits, compact diagnostics and targeted rechecking. Compare canonical source edits with typed semantic edits. Dense punctuation and structured output are experiments, not automatic token wins. |
| General resource responsibility | PRO-005, PRO-006, PRO-012, PRO-014, PRO-029, PRO-034, PRO-037, PRO-041; CON-004, CON-005, CON-009, CON-020, CON-030, CON-032, CON-038, CON-042 | Infer moves and cleanup while checking identity, phase, dependencies and every recoverable outcome. Cover files, sockets, SSH, transactions, cursors, locks, tasks, callbacks and device/foreign handles through reusable contracts. Generic Core phase/instance admission must be connected before claiming this coverage; process death and remote cooperation remain external. |
| Safe concurrent composition | PRO-009, PRO-020, PRO-030, PRO-044, PRO-045; CON-010, CON-020, CON-022, CON-029, CON-030, CON-041 | Scoped jobs, recovered linear results, disjoint edits, bounded channels, cancellation/quiescence and explicit recovery are attainable in admitted subsets. Preserve named progress theorems under their assumptions. General distributed liveness and arbitrary deadlock freedom are not implied. |
| Compact native deployment | PRO-021, PRO-032, PRO-039, PRO-040; CON-002, CON-016, CON-031, CON-032, CON-036, CON-037, CON-039 | Keep runtime facilities optional; erase static evidence where semantics allow; share compatible generic/drop/comparator bodies and specialize selected hot paths. Account for metadata, adapters and retained dependencies. Smaller source, narrower fields and fewer instantiations do not by themselves establish a smaller or faster application. |
| Adoption through existing software | PRO-001, PRO-013, PRO-015, PRO-019, PRO-023, PRO-026, PRO-031; CON-004, CON-011, CON-014, CON-016, CON-019, CON-021, CON-023, CON-041, CON-042 | Reuse C/native interfaces and current read-only Rust-host work, then extend carefully to mutation and richer data. Typed foreign adapters can support gradual migration. Python/library bridges retain their interpreter/package costs, and a new language cannot manufacture ecosystem maturity. |
| Libraries that remove whole operations | PRO-011, PRO-028, PRO-036, PRO-038, PRO-042, PRO-046; CON-017, CON-028, CON-033, CON-034, CON-036, CON-040 | Typed streams, collection traversal, schema-derived codecs and query APIs can replace repeated orchestration. Prefer ordinary libraries and bounded derivation over new grammar per domain. Preserve query/null/order/equality semantics, allocation/refusal, transaction effects and all shared implementation costs in fair comparisons. |
| Reusable verification and bounded generation | PRO-007, PRO-025, PRO-033; CON-007, CON-008, CON-017, CON-027, CON-033, CON-035 | Reuse proved library/translation rules and independent tests; automate finite checks and derivations. Optional stronger proofs can cover critical modules. Reject missing required evidence; optional optimization may fall back. General theorem search and compile-time execution require explicit budgets. |
| Later specialist coverage | PRO-004, PRO-008, PRO-010; CON-001, CON-012, CON-016, CON-026, CON-033, CON-035, CON-039, CON-041 | Arrays/tensors, GPU/device ownership and bounded solver/query packages fit the architecture as optional capabilities. Each needs its own numerical semantics, device adapters, correctness corpus and deployment measurements. These are later workstreams, not initial ecosystem replacement claims. |

### Where gains beyond 2x should come from

Treat total task tokens as the measured sum of teaching/setup, context retrieval, source/edits, tool responses and repair. Improve the largest contributors first. If an unchanged portion dominates the task, compressing syntax alone cannot reach the gate. Measure those portions before choosing more notation.

The main hypotheses are reusable high-level operations, inferred local custody/effects, generated checked cleanup/task plumbing, compact contract retrieval, small validated edits and fewer repair rounds. Their benefits overlap, so evaluate each ablation and the combined system. A macro that hides an entire benchmark algorithm, a helper available only to Surface, or generated Core used as an inflated baseline cannot establish an advantage.

Make the compiler a usable agent interface early. Candidate operations should expose a symbol's contract, the context required for a body, legal completions at a typed hole, a revision-checked edit, a bounded rejection explanation and a mapping from emitted code to required dependencies. These are proposed capabilities, not existing commands or a frozen tool schema. Count tool schemas, calls and returned data in the evaluation. Start with small deterministic summaries and edits; richer constrained generation follows when it earns its inference/checking cost.

Grammar-constrained generation can restrict syntax where the model interface supports it. Type-aware completion can additionally reject some impossible continuations. Hosted models without token-level control can still use validated edits and fast feedback. Neither mechanism proves user intent or arbitrary functional correctness, and novel syntax still needs unfamiliar-language tests. The [research notes](RESEARCH.md#agent-generation-and-optimization-follow-up) record primary evidence and its limits.

### Tradeoffs that need an explicit policy

- Compact source versus useful diagnostics: infer routine details, retain closed public contracts and report the minimum relevant failure slice.
- Strong resource checks versus general expressiveness: admit a documented decidable subset, provide explicit boundary evidence and expand through tested contracts; do not silently weaken obligations.
- Fast development builds versus maximum runtime optimization: use the existing admitted path first; keep optional expensive optimization separate while preserving observable behavior. This is not approval for a second backend before measurements justify it.
- Generic sharing versus specialized speed: measure both under a code-size budget; preserve semantic/layout/effect compatibility and include descriptors, stubs and indirect calls.
- Convenient sharing versus predictable memory: unique ownership stays the baseline candidate; optional reference counting, reuse or cyclic collection must justify retained runtime, pause and concurrency costs independently.
- Ecosystem reuse versus standalone size: expose the dependency cost of every bridge, library and service rather than moving bytes outside the measured executable.

### Execution order and proof of leadership

The initial scalar S1 cases, S2 source-to-Core path, source mappings and compact contract retrieval are implemented. Continue the broader S1 corpus alongside the next admitted integration slice. Prepare the six-task development pilot on implemented capabilities before broad grammar growth; keep the held-out S3 evaluation separate.

Next exercise the real Rust-host ordering and scoped traversal handoffs. Bring general resource families through their admission gates with the Core owners; general Surface protocol exposure, dynamic operation correlation and native adapter correspondence remain concrete prerequisites. Current Core already rejects ambiguous equal-field frame phases. Extend libraries and modules only with independent behavior and misuse tests. Measure compiler cost and binary attribution continuously; application-scale sharing/representation conclusions still belong to S6/S7 evidence.

The first pilot measures only executable capabilities and is not an S3 pass. Add resource/concurrency treatments when their S2/S5 admission paths exist, then run the preregistered held-out study and repeat it after material source changes. Minimal closed contracts belong in S2; S4 extends them into modules, dependency invalidation, caches and parallel checking. The milestone labels describe evidence obligations, not a strict waterfall that delays every safety or tooling feature until a later stage.

A leadership claim requires repeated wins against strong idiomatic, tool-assisted Rust/C++/Python/Mojo controls on the workloads they support, across multiple model families. Report first-attempt and eventual correctness, failures, total tokens and wall time, cold/incremental compilation, complete deployment bytes, startup/RSS and useful execution. The initial 0.80 established-language cost hurdle is a screening gate. Passing it or the 2x Core floor alone does not establish universal superiority. Keep the 47/44 catalogue dispositions and workload limits visible as scope grows.

## Architecture and responsibilities

```text
agent authoring tools
    -> Surface source / validated semantic edits
    -> parsing, names, closed interfaces, semantic checking and lowering
    -> Core source initially, or an agreed named-procedure interface later
    -> existing Core elaboration, checking and host admission
    -> reference execution or native lowering
```

Shahzad's team owns `surface/`: source forms, parsing, names, domain/type inference, diagnostics, interface summaries and lowering. Jeff's team owns `core/`: checked low-level semantics, runtime/native work, resource libraries and their interfaces. Coordinate any required Core extension before depending on it. The [Core interface guide](CORE_INTERFACE.md) records the reviewed boundary.

Higher-level means raising the abstraction available to agents, not requiring human-oriented syntax or a second execution runtime. Core supplies the fundamental checked operations and transitions. Surface conveniences should compose and erase into that foundation where possible; features with genuine runtime work must expose and justify their dependencies and costs. Do not add a Core primitive merely because Surface adds a spelling or convenience.

Reuse the root numeric prototype as a control and a source of tests. Do not copy it into Surface and label it integrated. The Core checker remains the checked lowering target; Surface still needs to establish the meaning and validity of its own source and the correctness of its translation.

The Surface implementation language is open. The earlier Rust frontend recommendation is a candidate, not an owner-imposed requirement. Use one existing Core execution path for bring-up before paying for another backend. The C bridge, structured Rust renderer probes and other backend experiments have different evidence and trust boundaries.

Select the checked Core root and ABI for each fixture. File and in-memory sources share admission. The read-only Rust exporter accepts reachable host projections and scalar calls. A scoped mutable traversal fixture uses its Plan API. Record the selected entry and provider obligations with the evidence.

## Semantic contracts before notation

Separate a value's meaning, legal-value contract and physical representation. The leading experiment is domain-directed inference: state reusable contracts at API/schema boundaries, infer routine locals and private signatures, and keep exported interfaces closed and inspectable. A shorter spelling for a machine integer is not the design experiment.

Specify checked bounded arithmetic, explicit modular behavior, exact integers and approximate floating families independently. Keep semantic bounds separate from optimizer range facts. Preserve intermediate failures, evaluation order, narrowing checks and failure observability across development, size and speed profiles. Do not introduce a hidden multiprecision allocator merely because a value lacks an annotation. Underconstrained defaults, exact-integer fallback and precision policies remain experiments.

Wire formats, foreign calls, packed storage, tensors and hardware still need explicit layout/precision contracts. Inferred compact storage may change representation only while preserving the declared value semantics. Current Core word operations cannot silently stand in for every signed, exact or floating Surface operation.

Build a canonical contract corpus covering negative values, zero, boundaries, division/remainder signs, intermediate overflow, narrowing, wrapping, shifts, NaNs, signed zero and serialization. Start implementation with a declared subset and reject unsupported behavior explicitly.

## Safety and feature placement

Preserve Core ownership and resource transitions through every success, failure, branch, call and task boundary. Memory reclamation and remote protocol completion are different obligations. Test partial initialization, early returns, cancellation and fallible cleanup. The [general resource model](RESOURCES.md) defines reusable protocol admission across 24 profiles: files, sockets, SSH/TLS, HTTP bodies, database leases/transactions/cursors, guards/permits, tasks/channels/processes, callbacks, devices, arenas, foreign handles and more. SSH remains a required intact worked example, not the scope limit.

Infer routine moves, borrows and effects only when unambiguous. Public ownership, escape, capability, error and layout contracts must remain auditable. Scoped exclusive lending and library-specific cleanup-error policies are research directions that require agreement with Core, not completed Surface features. Database epsilon predicates must not silently become language or key equality.

Carry the recovered independent ownership, dependency/access, validity, representation, mobility and outcome/effect facts through products, selected sum arms and generic wrappers. Separate scope-owned jobs from result observations. A dropped observation must not lose an unobserved linear result; cancellation must not return memory before the relevant completion/quiescence evidence. Retain existing model guarantees and staged implementation limits from [FEATURES.md](FEATURES.md).

Typed concurrent-program admission, parallel compiler checking and runtime scheduling are three separate requirements. Preserve Core's bounded channel/session progress results as well as prefix safety. The ambition of stronger static concurrency checking than Erlang must be evaluated on explicit protocol/custody/borrow/progress cases with a pinned baseline, not reported as general language superiority or arbitrary deadlock freedom.

Place capabilities deliberately:

| Responsibility | Placement and cost control |
| --- | --- |
| Source syntax, names, inference, diagnostics | Surface; small deterministic rules and bounded checking |
| Checked resource/control-flow semantics and host admission | Core; preserve its guarantees and coordinate extensions |
| Ordinary containers and protocol abstractions | Libraries where possible; use current checked collections rather than reimplementing them |
| Networking, crypto, database engines, Python bridges, tensor/GPU support | Optional packages/adapters with explicit dependencies and target tests |
| Grammar masks, semantic edits, API retrieval, formatting | Agent/compiler tools; include schema and tool costs in evaluation |
| Debug metadata, traces, heavy optimization | Explicit build/tool options with deployment and latency accounting |

Pure kernels must not acquire mandatory schedulers, collectors, reflection tables, network stacks or language VMs. Shared representation-compatible bodies and descriptor-based drop/comparison code are size experiments. Specialization earns a bounded budget through measured useful-work improvement, including dictionary, metadata and compile costs.

## Agent reliability and compiler budgets

Compare familiar text, compact canonical text and revision-checked structured edits over the same semantics. Freeze no production syntax before the held-out authoring gate. Prefer a small unambiguous grammar and canonical operation spellings; measure tokenizer tokens rather than character count. Grammar-constrained generation can help parsing where supported, but it does not prove types, ownership or behavior. Do not silently repair ambiguous source.

Provide bounded diagnostics with stable codes, spans, symbols, expected/actual contracts and relevant dependencies. Expose compact API summaries. Revision-checked edits must reject stale inputs and recheck the affected dependency slice. A universal one-shot correctness guarantee is not attainable from syntax alone.

Bound inference, generic expansion, compile-time evaluation, diagnostics and optional optimization. Preserve checks when optimization evidence is missing or times out. Required safety evidence must be established or compilation must fail.

Use closed interfaces and dependency-tracked queries for incremental checking. Public range, effect, layout or ownership changes invalidate callers. Compare worker counts and cache modes for identical diagnostics and checked results. Give small projects a sequential path when parallel scheduling costs more than it saves. Runtime parallelism is a separate requirement from parallel compiler checking.

Investigate [command-specific qualification footprints](../docs/research/qualification-footprints.md)
as an S4 tooling candidate. Bind actual compiler/install inputs, embedded DSL,
loaded provider closure, options, native headers and Reference products; the
current sixteen checks alone are insufficient. First freeze a bounded inventory
and independent invalidation controls, then compare it with the conservative
whole-Core-tree policy. Preserve original tool/build identity and complete
snapshots; required semantic checks remain required. The separate reproduced
[embedded-input gap](../docs/research/embedded-build-inputs/README.md) has a focused
Core-owner fix and establishes no compiler-speed or cache-policy win.


## Milestones and gates

These are deliverable gates, not calendar promises. Preserve the existing G0-G6 and B001-B017 identifiers in the research roadmap.

| Surface milestone | Deliverable | Exit evidence | Existing gate/backlog |
| --- | --- | --- | --- |
| S0 — consolidated context | This plan, decision ledger, Core boundary, evidence map and checkpoint | Source links and status claims checked; no implementation implied | Research/context checkpoint |
| S1 — semantic baseline | Versioned value/resource/concurrency contract corpus and declared first subset | Independent expected outcomes; boundary/intermediate-failure, custody, SSH and other profile cases; unsupported cases explicit | G0; B002, B004, B005, B016 |
| S2 — first complete paths | One development candidate through admitted Core entries: scalar controls, ordering host procedure and a scoped mutable traversal | Match independent outputs/errors; reject overlap, readonly mutation, escaped loans and invalid host entries; preserve callback indices and owner outcomes | G1; B004, B007, B016 |
| S3 — agent authoring comparison | Familiar, compact and structured authoring across the delivered value/resource/concurrency subset | Minimum source and whole-task ratios at most 0.50 against fair direct Core; continue improving beyond the floor, with separate established-language baselines; retain success/repair/runtime costs | G2; B003, B010, B017 |
| S4 — modules and compiler budgets | Closed interfaces, deterministic diagnostics, invalidation and bounded generics/inference | Private/public edit tests, corrupt-cache rejection, cache/worker agreement and cold/warm CPU/RSS | G3; B006, B009, B010 |
| S5 — useful safe programs | Compositional records/sums/wrappers, scoped observations/linear results, admitted resource profiles and resource-aware lowering | Preserve SF/RP acceptance cases, cancellation/quiescence and partial initialization; review each Core/driver dependency | G4-G5; B002, B004, B007 |
| S6 — representation and size trials | Storage, sharing, specialization and optional backend/memory alternatives | Matched semantics/features, full retained-code attribution, useful-work measurements and compiler cost | G3-G5; B009, B013-B016 |
| S7 — application migration | Larger independently validated Defra components and full deployment comparisons | Pinned full/lean capability bundles, independent parity/FFI/migration/recovery tests and actual target execution | G6; B008, B011-B014 |

S2's development notation may evolve after S3; an experiment is not a syntax freeze. G0 and G1 have useful numeric-prototype evidence, not a completed Surface implementation. S5 adds features incrementally rather than delaying all validation until a broad language exists.

### Checked async operations: staged follow-up

The [Nuclei source study](../docs/research/async-operation-contracts.md) refines existing resource work rather
than introducing another roadmap. Finish the direct collection bindings first.
Then version the S1 operation contract and freeze independent event histories
and Core/adapter assumptions for one single-shot owned-buffer read. First connect
it through Surface, checked Core and a deterministic scripted native adapter,
without a scheduler. This tests custody and receipt handling, not OS behavior.
After its mutation controls pass, connect one real backend and scoped task
handling with one worker. Cancellation must preserve in-flight backing until
target terminal evidence; task termination is a separate fact. An unresolved
outcome transfers an explicit obligation, not a usable buffer.

Library policy should remove repetitive lifecycle plumbing while preserving
meaningful choices: abandoned-read data, partial-write progress, pending recovery
and shutdown responsibility. Existing synchronous trap finalizers cannot silently
become async settlement or start a runtime implicitly. Review new interface needs
with Core's owners. Preserve Reactor's correlated receipt tags in the first
adapter. Reactor/DeviceGrants, Capture and TaskProtocol are separate models,
not callable source ABIs; the connector must establish the claimed bridge.

Only after the first path qualifies should S5 add partial writes, multiple
operations, callback drain, bounded channels and cross-shard transfers. S6 then
compares optional local/sharded executors and continuation sharing with matched
deployment bytes, startup/RSS, p99/throughput, allocation and compiler costs.
Repeat S3's complete agent accounting on the delivered profiles. No mandatory
runtime, new syntax freeze, performance win or general completion proof follows
from this research. The [independent test families](../docs/research/async-operation-contracts.md#independent-tests-before-implementation)
define the required failure and mutation controls.

For S2, keep a small bounded scalar kernel and a fallible/owned-buffer fixture as controls. Follow the recovered joint handoff for the first real targets: one ordering procedure through `nativeC bind-rust` and the linked C worker, then one mutable traversal through the admitted Plan/callback contract. Preserve source mappings and positive/rejection fixtures. Coordinate with the Core/interop owners; this plan does not reserve their implementation paths. The general resource contract and a representative multi-family checking corpus must be evaluated before claiming syntax token wins for resource-heavy programs. Re-run the authoring gate when significant new source features change that burden.

## Acceptance and limits

Use the existing [24 requirements](../docs/vive/05-requirements.md) and [full evaluation protocol](../docs/vive/11-evaluation.md), augmented by the owner-directed minimum 2x efficiency gate (ratios at most 0.50) against Core. The existing 0.80 whole-task hurdle against suitable established-language baselines is a separate comparison. A feature-equivalent Defra deployment targets at least 20% smaller footprint with at most 5% throughput regression. These are unachieved research targets requiring independent evidence.

Pin source, tools, workload, target, safety behavior, exports and dependencies. Count static/dynamic libraries, host runtimes, metadata and required sidecars. Keep fresh-input/first-call costs distinct from prepared-input steady state. Rust interoperability must eventually handle original host data without caller-visible repacking or cache rewrites, with checked lifetime/mutation contracts; current borrowed/renderer experiments do not establish that goal.

Stop or simplify when a candidate worsens agent success, needs weakened safety, hides dependencies, or offers no meaningful end-to-end benefit over improved tooling on an existing language. Keep the constrained-language/tooling alternative as a falsifier. Reuse optional libraries before expanding the language core.

Current Surface implementation status is **scalar-0 development subset implemented**. The first S1/S2 scalar checkpoint passes independent full-flow tests; broader S1/S2 work remains in progress. Read [PROGRESS.json](PROGRESS.json) before claiming work and update it after material changes.

## Maintained language reference

[Surface S0](spec/SPEC.md) and [Core C0](../core/spec/SPEC.md) supply paired rule references and local HTML editions. The shared VC contract, reviewed source lock and separate Core/Surface conformance reports are maintained under [docs/spec](../docs/spec/README.md). S0 remains a candidate beyond scalar-0. Broad resource cases, host/traversal connectors and the held-out authoring study remain pending.

### Opaque-owner implementation checkpoint

The first synchronous owner connector now emits real checked Core from Surface
source; see [the independent replay](tests/resources/owned/README.md). It binds
one opaque unanchored ordinary owner, keeps ordinary finalization/error policy
explicit, and generates cleanup only for modeled Surface traps. The thirteen
original cases and later boundary holdouts retain separate evidence. This is an
S2 connector milestone, not completion of S5, the 24 resource profiles or the
minimum 2x whole-agent token gate.

Next preserve this primitive while evaluating compositional ordinary scope
handling, consuming/retained refusal, distinct library finalizer policies and
multiple dependent obligations. Freeze independent examples before extending
source admission. Anchored views/loans, generic owners and asynchronous cleanup
require their own Core interface review and full-flow cases. Keep the explicit
form as a semantic control for any future shorthand, and count the binding
adapter and error policy in token comparisons.

### Private policy composition checkpoint

`05ed358` admits explicit private copyable outcome inputs, with independent
argument snapshots and exact nominal contracts. The frozen 176-case corpus and
later alias/width/propagation controls run through both lowering strategies and
both C compilers. Refactoring the resource client into ordinary helpers retains
the original thirteen-case oracle, including one cleanup on a helper trap. See
[the corpus](tests/parameters/README.md) and
[evidence](../docs/spec/results/surface-parameters.json).

Measure complete cold source before treating reuse as a token reduction. A
helper shared by several tasks must have its declaration/setup cost allocated
fairly to both treatments. Next separate operation completion from ownership
release: Core's [held-cursor example](../core/design/protocol-obligations/regolith/README.md)
shows that both close outcomes can retain a resource and its original
transaction. Do not map that close to S-OWNER-001's consuming trap finalizer.
Freeze acceptance/refusal, identity, retained-obligation and trap-exit behavior
before choosing a broader Surface contract.

### Owner-transition checkpoint

The independent twenty-case corpus now lowers private immediately matched
owning outcomes through existing checked Core calls. Closing can return a held
resource on success or error; its new binding and terminal handler precede
returned-word guards. This realizes a bounded part of the retained-obligation
plan without conflating close and release. See [S-OWNER-002](spec/SPEC.md#s-owner-002)
and the [full-flow corpus](tests/transitions/outcomes/README.md).

Next evaluate complete source, including ordinary wrapper and terminal-policy
bodies, before claiming compression. Keep the explicit form as the control for
any scoped shorthand. Extend to retained-input refusal or different returned
owners only after freezing independent identity, refusal, trap and cleanup cases
and reviewing Core occupancy. Async pending-close evidence remains a separate
research input, not permission to infer retries or cancellation cleanup.


### Retained-input checkpoint and next compression experiment

`5fa23cf` maps a refused Core call's retained input to a fresh Surface arm binding,
with the old source name unavailable on both exits. The original twenty cases
plus four independent retained-transaction cases pass Clang/GCC; later discarded
scalar guards preserve cleanup before validation. The ordinary terminal policy
remains explicit. See [S-OWNER-003](spec/SPEC.md#s-owner-003).

Complete source costs 912/917 tokens versus 896/898 for the preceding Surface
client. Removing a forwarding wrapper alone did not reduce the task's source.
Next evaluate ordinary scoped finalization with a library-selected, typed error
combiner against the existing explicit clients. Freeze behavior before adding
syntax: ordinary success/error and early returns, acquisition refusal, argument
and body traps, cleanup refusal, simultaneous causes including zero, and a trap
in the combiner after the owner has already been consumed. A scope must not hide
an unconsumed retry owner, overwrite a primary error or finalize twice.

Keep the explicit form and full policy/declaration bodies in both source counts.
Compare more than a single tail-return example; the current explicit helper
already finalizes once without repeating cleanup in each branch. Do not adopt a
new spelling unless it improves measured authoring cost or independently observed
error rates while preserving Core admission and runtime behavior. This is a
bounded experiment, not a universal cleanup wrapper or production syntax freeze.

### Private retained-owner composition

The scoped syntax screen in [the authoring notes](authoring/resources/scoped/README.md)
parks both new spellings: neither beats the explicit source control. Implementation
`fd5b956` instead reuses `edit` for one private retained-owner helper, with no new
keyword. It passes the original resource oracle and later parameter/propagation
controls; caller-selected finalization remains explicit. See S-OWNER-004.

Next measure complete helper source and test composition on a second resource
policy before considering shorthand. Freeze separate policy/operation examples
and refusals first. Evaluate private consuming helpers only with both-exit
responsibilities, early returns, argument traps and independently observed
finalization. Do not infer that one retained owner generalizes to loans, multiple
owners, async completion or automatic error combination. The minimum 2x source
and whole-agent gates remain unmet.

Resource custody is separate from external completion. A failed submit or wait
may leave an operation unresolved even when the same owner returns. Model any
library-specific completion uncertainty explicitly; a retained owner does not
imply rollback, safe automatic retry or unchanged remote state. Preserve this
boundary in the next independent policy corpus.

### Explicit uncertainty composes with owner helpers

The [ticket corpus](tests/resources/commit-ticket/README.md) now exercises an
independent second policy using existing transitions and private `edit` helpers.
A transaction is consumed into a local tracking ticket on submission; external
commitment and acknowledgement remain distinct. Optional resolution is explicit,
known success does not poll again, and release never implies rollback. Twenty
frozen cases pass both emitters and compilers, with separate source/provider edits
that settle custody but lose uncertainty or external state. No new language rule
was necessary; this is bounded protocol evidence, not distributed recovery.

Next evaluate the authoring cost of the full policy and binding surface before
adding shorthand. Keep honest negative measurements: the prior one-task nested
helper source is 415 tokens versus 329 direct. General reusable contracts must
remove repetition across actual tasks rather than merely moving it to hidden
helpers. Consuming private bodies, multiple owners, loans and cancellation still
need separately frozen obligations and tests.

### Retained resources through ordinary loops

[S-OWNER-005](spec/SPEC.md#s-owner-005) now allows loops that preserve one owner
on condition/back/break/continue edges. Twenty independent real-file cases pass
both emitters and compilers; caller returns and the zero-iteration cleanup path
remain distinct. This enables repeated synchronous work without duplicating
acquisition/finalization around each item, using the existing loop syntax.

Keep acquisitions, changing owner phases inside a loop, multiple owners, loans
and cancellation outside this slice. Future cursor/storage wrappers must retain
their actual library protocol rather than infer disposal from break or error.
Measure complete authored examples and tool context before claiming token gains;
capability and cost remain separate gates.

The next resource-composition work is scoped in the [obligation plan](authoring/resources/obligations.md).
The three-cause value corpus is qualified separately from owner cleanup. Preserve
ordinary failure payloads before relaxing live-owner limits, and derive cleanup
from per-edge custody rather than assuming lexical nesting always stays live.

### Qualified two-owner continuation

The 42-case nested-owner corpus and six later branch-join holdouts now pass the
actual Surface/Core/reference/native path. Consumption follows acquisition order
in reverse, and joining paths preserve the remaining cleanup continuation. Both
C compilers exercise physical identity, ordered effects and all ordinary cause
combinations; a same-nominal wrong-handle mutation admits but is detected. The
original one-owner sources and oracles remain controls. See [S-OWNER-006](spec/SPEC.md#s-owner-006).

Nested-transition/continuation holdouts and the [independent authoring
comparison](authoring/resources/nested/README.md) now pass. The simplified
Surface/Core client ratios are 0.681/0.664, or 0.774/0.761 with the shared provider;
the minimum 2x target remains unmet. Continue checked reusable contract and
factored copyable-outcome experiments. Include
provider declarations and diagnostic repair context; retain zero-valued causes,
refused acquisition and modeled-trap behavior. Do not infer a 2x win from wider
expressiveness or generated Core verbosity. General `using`, cancellation,
borrowed graphs and broader RP profiles still need their own contracts and gates.

The private-inference client uses 506/497 tokens. The strongest qualified Core
control now uses its checked-close helper at 638/638 tokens: ratios 0.793/0.779,
or 0.862/0.852 including the provider. Preserve the earlier controls as historical
comparisons. A flat-match sketch saves only six further tokens and remains
unimplemented; the minimum 2x and whole-agent gates are still unmet.

The [bounded pure-module experiment](authoring/modules/README.md) is implemented
and qualified. Canonical nominal identities, explicit qualifiers, closed public
signatures, file-aware diagnostics, aggregate graph limits and dependency-aware
edits now have independent witnesses. The root-only writer remains distinct
from a multi-file transaction. Named sums, resources and Core bindings cannot yet
be imported through this profile.

Next freeze complete-source/retrieval comparisons for one, two and eight clients,
including a flat Surface control and ordinary handwritten Core modules/helpers.
Count all dependencies, contracts, tool replies and repairs; moving declarations
is not itself a cold-source saving. Use observed overhead to select the next
reusable operation or qualified module boundary. Before
adding a product of outcomes, preserve role identities and zero failures without
exponential source/checker expansion. A changed public report needs an explicitly
counted adapter when compared with the existing four-word report. Screen syntax
against these obligations before freezing an implementation choice.

### Concrete next Core boundaries

The reviewed `heap_peek_mut_edit<T>` in `core/std/binary_heap.vive` returns both
`HeapRootEdit<T>` and the removed `T`; `heap_edit_close<T>` consumes both on
success and retains both on refusal. For owning `T`, two-live-owner support is
insufficient: the current Surface call shape still accepts one owner formal and
one selected owner per outcome. Evaluate a checked monomorphic adapter or a
separately qualified wider call profile. Do not discard the item's custody,
confuse release with repair, or introduce a database-specific primitive.

Core's opt-in FIFO study offers `FifoProgress.emitBounded p e bound` for the same
checked System executable that is emitted. A consumer must require `.ok` from
that hook; the diagnostic `Screen` command can exit zero for wait/inconclusive
and is not admission. The current profile is one active System task, not typed
storage, a forked scheduler or a general native progress proof. Preserve its
empty-output refusal behavior if evaluating a future Surface route. See the
[Core study](../core/design/protocol-obligations/fifo-progress/README.md), introduced
at `7ac5df10`; default Surface emission is unchanged.

## Module reuse and context follow-up

The qualified [module reuse study](authoring/modules/reuse/README.md) counts every
shared body and compares flat/modular arms on both sides. Best source ratios are
0.667 for one/two clients and 0.720 for eight, so the minimum remains unmet.
Structured reachable context costs more than a complete source read on these
tiny programs. Next test a checked-source reply and optional byte-based format
selection, preserving validation, exact graph revisions, external-library limits
and invalid-selection rejection. Keep structured context for larger selections,
measure actual request/reply tokens, and retain any losses. No implicit prelude,
new source notation, hidden helper or native runtime is justified by this result.
Named-outcome/resource module composition needs its own frozen behavior and
admission contract; it is not implied by the pure-module implementation.

## Qualified shared error-policy accounting

The [error-policy reuse study](authoring/modules/outcome-reuse/README.md) is
qualified across flat/modular Surface and handwritten Core, with 192 independent
cases and both compilers. Counting at `a34c3786` retains every source/dependency:
best Surface/Core ratios are 0.773/0.717/0.685 for one/two/eight clients. Core
sharing is available equally. The minimum 0.50 and whole-agent gates remain unmet.
Reachable structured context costs 1.64/1.67 times plain source at eight clients;
checked-source/auto improves it but still costs 1.37/1.38 times. No new shorthand
or hidden prelude follows from these measurements.

Next assess bounded resource-module composition and ordinary multi-outcome
policy composition against this evidence. Keep resource identity, nominal roles,
zero-valued causes and exact finalization duties. A compact product or policy
form must avoid exponential source/checker growth, specify its own transport,
and count an explicit adapter when compared with the existing tagged report.
Freeze independent behavior and rejection cases before any implementation.

The later independently qualified conditional-select Core controls change the
strongest comparison to **1.048/0.928/0.818** for one/two/eight clients. Retain the
original counts as historical controls. Ordinary reuse alone is clearly not a
2x mechanism here: one client loses, and eight save only 18%. Encapsulated
resource modules are now qualified with scalar/copyable public
wrappers and private owner bindings; lexical finalizers, nominal identity and
provider grants are preserved. This enables correct reuse, not a token-gate pass.
Evaluate linear multi-outcome policy composition separately before changing source or result ABI.

## Closed scalar products checkpoint

The bounded [private record slice](tests/records/README.md) implements part of
SX-08/SF-007 with a separate nominal RecordType and untagged word-slot lowering.
Construction/projection/copy/wholeassignment and private helper snapshots pass
independent Source/context and actual Core/Reference/native checks. No permanent
three-field ceiling or native public layout is selected. The
[private library extension](tests/records/modules/README.md) now preserves qualified
record/field-domain identities, private visibility and complete source revisions
behind public scalar wrappers; 24 Reference/48 native reused observations pass.
The [nested extension](tests/records/nested/README.md) now supports acyclic
same-module private products, recursive snapshots and transitive context.
Its original/reused runtime passes14 Reference/28 native; the separate informed
four-level replay passes2/4. Owner/loan/host/outcome fields, public record transport
and generic wrappers remain separate work. Exact private record input inference now passes its separate Source/runtime
checks; explicit public/Core/owner types remain required. Closed public record Source contracts now pass the separate privacy/API and
scalar-wrapper runtime gates; no native record ABI is selected. Next evaluate
copyable irrefutable record bindings with exact nominal fields and one RHS evaluation. First-failing guard traces remain explicitly unqualified. Measure matched
helper/client costs against equally factored Core before a compression claim.

## Qualified resource encapsulation and next experiment

The [resource-module corpus](tests/modules/resources/README.md) passes both
compilers at `8be685ad`: 336 Reference /1,008 native observations each, exact
physical handles and cleanup order, located privacy/custody refusals, foreign
grant refusals and an admitted wrong-owner control. No owner crosses the public
wrapper contract. The two-direct-owner and one-retained-helper limits remain;
imported transitions and borrowing require their own future connector.

Next screen linear composition of several independent ordinary outcomes before
adding syntax. The three-cause tagged example needs an alternative for every
failure subset, but a typed product or explicit policy may retain separate causes
without enumerating those subsets. First freeze role identities, zero-valued
failures, evaluation/cleanup order, early traps and transport expectations. Count
complete helper/provider/adapter source and compare existing Core conditional
selection and shared helpers on equal terms. Retain negative results; do not
claim a shorter result representation is compatible with the existing tagged
ABI without an explicit, counted conversion. Require independent full-flow
behavior tests before admitting any new Surface construct.

The subsequent [routing screen](authoring/outcome-routing/README.md) now retains
complete candidate counts. Neither expression matches nor an explicit total
policy approaches the provider-inclusive 2x target on the two-owner workload;
neither is implemented. The 24-site census identifies repeated return branches,
but does not make them the only development priority. Next examine closed
copyable-outcome interfaces across modules, so ordinary libraries can reuse
policies without scalar flag/payload reconstruction. Freeze exact public ABI,
nominal closure, invalid tags/payloads, copy semantics and source/context behavior
before changing the compiler. Keep public owners, borrowed values and general
resource protocols separate. Evaluate this as compositional capability as well
as source cost; do not promise a token gain before complete accounting.


## Vector integration and the next compression problem

The [real-vector corpus](tests/collections/vector/README.md) qualifies the
existing opaque-owner/loop path against forced relocation, allocation refusal,
retained contents and cleanup. It needs no new Surface syntax. Both independent
handwritten Core controls pass the same literal cases. The stronger direct
control costs 377/376 authored tokens versus Surface's 702, including its
270-token adapter; full source closures are 2,047/2,048 versus 2,372/2,374.
Keep this loss alongside the earlier 2.15x forwarding result.

Next scrutinize checked typed-library binding and actual source repetition before
adding syntax. Even a free adapter leaves the current 432-token Surface client
larger than direct Core. A shared-library closure cannot stand in for actual
agent retrieval or source authored for the task. Preserve nominal domains,
ordinary refusal, retained contents, cleanup and cold setup in any candidate.
Records, scopes or infallible-call summaries need independent contracts; an
absent Core error payload is not a certificate that a call cannot refuse.


### Qualified resource interfaces and the next cost comparison

The [bounded instance connector](tests/collections/direct/README.md) now removes
the vector adapter and preserves the full frozen allocation/value corpus,
FIFO holdouts and distinct source/module resource identities. Authored Surface
source falls to 451 tokens, still above the strongest Core control at 377/376.
Both source and whole-agent minimum gates remain open. Keep earlier routing
screens and their losses; do not revive an unqualified shorthand as a solution.

The reported application composition blocker now has a qualified opt-in route:
[`--export-name`](tests/named-exports/README.md) preserves default output/API and
makes named shared helpers private. Four inline/shared mode pairs pass actual
Core/Reference/native tests. Paired D45/C44 and independent peer replay are
published at `3cab5ec8`; this is source composition, not a token win.

The [reusable opaque resource modules](tests/collections/opaque/README.md) are
qualified and published in D46/C45 at `21bb5ba2`: defining-module provider
authority, public edit helpers, private finalizer trap paths and closed host ABI.
The original vector allocator corpus and independently authored client pass;
the first prototype's successful private-constructor forgery remains a regression
witness. Owner signatures cannot be inferred through the scalar path.

The qualified one-client recount loses: 460 authored Surface tokens versus
377/376 for direct Core; complete closures are 2,130/2,132 versus 2,047/2,048.
Next recover or explicitly reconstruct exact matched multi-client controls and
qualify each changed input. Count the actual common library's public/private
interface, every client and dependency closure; preserve the single-client loss.
Use the strongest qualified direct Core programs with ordinary library reuse.
Follow with multi-client generation/repair tasks that count API retrieval,
diagnostics and all model turns. Source reuse alone does not pass S3.

The [exact recovered comparison](tests/collections/opaque/accounting/README.md)
now qualifies both forms and direct Core controls. Shared Surface costs 864
tokens for three clients versus direct Core's 744/741; repeated cold closures
also lose. The next active diagnostic is actual multi-client retrieval,
generation and repair, with a fixed interface and bounded feedback. Preserve
all failures, model usage and cold teaching costs; do not attribute reuse to
agent savings before those observations exist. Core owns the next paired
edition for its proposed borrowed map context; this accounting adds no language
contract and does not admit Surface byte borrowing.

Anchored/split-result operation lowering follows this boundary work. Keep
physical anchor identity, target/ack phase distinctions and explicit pending
responsibility separate; a synchronous terminal finalizer cannot settle an
in-flight external operation.

The Core scripted owned-read library is a reviewed prerequisite, not a Surface
or OS adapter. The cross-layer [S1 operation corpus](../docs/research/operation-contracts.md)
now freezes 13 histories and 93 intermediate checkpoints before its new model
or Surface lowering. Preserve separate backing access, receipt identity and
responsible ownership, including an unresolved shutdown prefix. The independent
model passes all checkpoints and ten policy mutants at `5309173c`; coordinate
a source profile before implementing S5. Keep the existing synchronous finalizer restrictions and S3 minimum gates.

The [Core-reviewed source boundary](../docs/research/operation-source-boundary.md)
now records the eleven actual procedure interfaces, exact slice anchors and
separate backing/identity returns. A decoded receipt is disposable; the permit
inside the pending state carries the duty. Next freeze paired positive/misuse
source neighbors for one anchored transition and a bounded linear result before
new admission or lowering. General async cleanup, OS adapters and public host
transport remain outside this proposal; D47/C46 and current synchronous behavior
are unchanged.

The next bounded step now has a [private typed-unit connector](tests/operations/retire/README.md):
one retained view, one incoming duty, and a terminal that consumes it on both
ordinary exits. Frozen source/native controls and the independent Core-team
receiver distinguish ordinary refusal, a post-consumption domain trap and real
allocation denial before minting. No implicit pending finalizer is inferred.
After paired-contract review, extend the independent source corpus toward split
completion returns: returning backing while retaining a late-ack duty must not
collapse into one synchronous owner. Freeze that next boundary before emission.
Keep the minimum source and whole-agent token gates open; this connector is a
correctness step, not an efficiency result or a general async implementation.

The [explicit operation-body probe](tests/operations/composition/README.md#experimental-explicit-body-source)
now qualifies actual parsed source through Core/reference/native while remaining
outside the public module loader. It preserves all duties on explicit or
identity-forwarded exits. Following Core's D53 handback, D54 admits the bounded
[direct-continuation profile](tests/operations/composition/ADMISSION.md).
Fresh public-source qualification at `54450d13` passes 85 CLI receipts and the
independent 6 Reference/48 native receiver, including allocation refusal and
three admitted policy mutations (18/18). The earlier probes retain their actual
pins. Independent review exposed and helped repair positional return-order and
diagnostic defects before public admission.

Its [source screen](authoring/operations/README.md#explicit-body-experiment) now
qualifies direct continuations at 43 tokens versus 94 for the shorter admitted
Core control, with only about 3.6% saved when the provider is charged. The
[context screen](authoring/operations/CONTEXT.md) selects complete declarations
for both languages: roughly 78% fewer retrieval tokens for one operation, but
only about 8% fewer tokens for the client plus that shared context. Defer a new
table encoding; its extra one-operation saving is only 4–5%. Identical custody
queries survive two stale-event behavior mutations, so provider intent and
independent behavior evidence remain separate from typed contract retrieval.

Next integrate selected ordinary provider metadata into a bounded retrieval tool
and expand independent client tasks beyond this fragment. Compare complete useful
control flow and lifecycle work, including the same helpers and retrieval options
for direct Core. Measure repair and failure cost when an authoring study is
authorized; the stopped paid cohort remains stopped. Preserve explicit exchange
refusal, exact roots, raw-word restrictions and matched runtime observations.
Broader owning composition, event adapters and complete lifecycle authoring remain
open, as do the aggregate and whole-agent minimum gates.

The [next settlement control](tests/operations/settlement/README.md) now qualifies
a complete three-call Core client: acknowledge, recycle or retire, and explicitly
close a reusable identity. A stale acknowledgement returns the original duty.
Seven source pairs and 6 Reference/36 native observations qualify that boundary;
a separate 8/48 holdout observes the actual next generation through MAX and
detects a constant-generation provider. The physical adapter remains separate.

The [bounded internal tree](tests/operations/settlement/nested/README.md) now
derives from fresh checked declarations and matches both independent receivers
at `6ea6e1ee`. Every call binds complete formals to exact frame slots, preserves
ambient duties and carries both ordinary exits. Leaves of an outer exit agree
on complete live membership; return-list permutations preserve result order.
Explicit disposal and finite budgets remain, with no raw-word arithmetic.

Forced callee-refusal continuations now pass their separate 60/360 receiver and
14/14 mutation controls at `e5767a16`. The [ambient-duty controls](tests/operations/settlement/nested/ambient/README.md)
also qualify mandatory custody across successful and genuinely refusing calls,
plus actual same-path provider edits. Next compare explicit role maps with
unique checked-role selection in an experimental source form, and declare word
result positions before lowering so return expressions cannot reorder the ABI.
Ordinary outcome merging must remain an explicit policy; identical exit masks
alone do not authorize discarding a refusal. Keep complete context and glue in
the comparison against concise direct Core. Core's now-published five-exit
parallel construct is a separate integration target. The paired D55 references
have been handed back for a later Surface edition; internal experiments alone
do not change their public grammar or admission.

### Result compatibility and the failed compactness gate

The explicit [result-frame control](tests/operations/settlement/nested/source/named/README.md)
qualifies legacy membership, named binding order and independent native lifecycle
observations at `d413fd4f`. The compatible header plus per-return labels costs
53/103, 64/103, 72/134 and 67/124 tokens against the same concise Core clients.
All four miss the minimum 2x, and shared context further dilutes the gain. This
is useful negative design evidence, not a reason to relax the gate or admit the
earlier incompatible positional candidate. Retain both research controls.

Next compare at most a few precise result-schema mechanisms: deterministic
named rows, an explicitly distinct value-return construct, or checked transfer
to ordinary named locals. Existing bare return membership must remain unchanged;
provider discovery order or inserted resource duties cannot move word results.
Independent full-width/native ordering, forced outcomes, fresh provider changes
and complete cost accounting remain gates. No alternative is adopted by this
planning entry, and no new public Surface/Core specification contract is granted.


## D60 lexical admission and the next composition gate

The qualified private lexical profile now supplies an explicit checked incoming
role and static terminal handlers in one source unit. D60/C59 preserves existing
initial-outcome returns, exact roots, complete live frames and closed host/import
routes. See the [admission guide](tests/operations/whole_read/lexical/ADMISSION.md)
and [full operation study](../docs/research/operation-composition.md). The
original missing-input and unequal-frame forms remain refusal controls.

The next S1/S5 slice is [stored resource outcomes](../docs/research/stored-resource-outcomes.md),
a separate capability from immediate handler dispatch. Freeze independent owner
identities, two simultaneously held choices, reverse consumption, construction
refusal, partial progress, anchored escape and hidden-arm fault cases before
implementing new syntax. Use Core's ordinary two-buffer library as the first
executable control. Its inline representation and conditional disposal rules
remain Core research; coordinate any dependency before changing the interface.

For S2, qualify a proposed Surface connector through real public tools, Core
admission and Reference/native receivers, including fresh-provider repairs and
same-type wrong-value controls. For S3, compare complete clients and retrieval
against the strongest concise Core control. The measured 2.65x isolated lexical
client does not meet the whole-agent gate: shared source/context leave only
about 4.6% savings in the disclosed screen. Continue reducing complete task cost
without hiding library work, weakening obligations or restarting the stopped
paid authoring cohort.


### Observe failure policy before scope syntax

The existing opaque-owner stored-choice control now qualifies both lowering
strategies and real native cleanup, while complete source needs 812/811 tokens
versus the original Core client's 404. Its scalar test adapter merges ordinary
error and trap, so preserve those observations at their stated scope.

The [review disposition](tests/resources/stored-choice/surface/REVIEW.md) leads
to a new G0 gate: [31 frozen lossless histories](tests/resources/stored-choice/lossless/README.md),
direct Surface tag/payload observation, distinct failure codes and ordered events,
a guard/policy-matched Core control, and a scripted Reference twin. Include the
Core team's consumed-result and ingress holdouts; obtain and inspect its stronger
455-token control rather than pretending the original has full semantic parity.

That finite manual G0 baseline now passes 279 native observations at `5393ff1c`
and 93 scripted Core Reference observations at `4b084b83`, through inline Surface,
shared Surface and an independent manual Core control. Shared outcome/payload,
event and allocation-attempt fields agree. Scripted leaves remain separate from
real descriptor effects. All 668 Surface tests pass; broader profile, native
refinement and agent-efficiency gates remain open.

The [frozen experiment](tests/resources/failure-scope/PROPOSAL.md) proposes an
explicitly marked lexical acquisition that cleans
up on failure exits. Require a selected error-precedence policy with no default,
continue admitted cleanup after finalizer refusal, preserve traps, and keep success
consumption explicit. Desugar into existing owner matches before custody checks;
unmarked source, diagnostics and emitted programs must retain their behavior.
Exclude owner-carrying refusal propagation, nested expression propagation, loops
and new return representations initially. This is a proposed bounded experiment,
not an adopted grammar or proof of native preservation. Coordinate paired spec
changes before source admission. Broader representative tasks and whole-agent
measurements remain necessary for the minimum 2x gate.

### Bend 2 follow-ups across the stack

The [pinned source study](../docs/research/bend-2-source-study.md) adds mechanisms
and falsifiers to the existing milestones; it does not select a Bend dependency
or replace the immediate failure-scope gate. Its eight local probes cover only
the original checker/compiler APIs and finite native/JS execution. Bend's small
kernel and its generated program are separate trust boundaries.

- **S1/G0 and S4/G3:** track reviewed obligation statements *and their specification
  dependencies*. Deleted, weakened, vacuous or unsupported obligations must not
  silently pass. Keep existing VC/SF/RP IDs and independent behavior oracles.
- **S3/G2 and S4/G3:** compare local checker fast paths, deterministic normalization/
  inference/proof budgets, typed goals and atomic cache publication. Preserve
  admissions and diagnostics; include whole-agent repair/context cost, cold/warm
  compilation, CPU/RSS and interrupted/concurrent/stale-artifact controls.
- **S2/S5/G4–G5:** validate selected Surface-to-Core rules against the intended
  statement and both custody exits. Proof-only changes should preserve selected
  native artifacts; proof tooling must remain absent from deployment roots.
  Required evidence cannot fall back to unchecked execution.
- **S5–S6:** compare closed layouts, borrowing, sharing and storage reuse while
  preserving allocation refusal, partial writes, modeled traps and exact owner
  custody. Runtime-representation limits must appear in admission/contracts or
  explicit fallible behavior; mathematical proofs alone do not establish them.
- **S6/G3–G5:** explain retained roots over Core's checked graph and compare leaf,
  sequential, CPU-task and GPU bundles with full dependency/sidecar bytes. An
  optional pure fork/join experiment must also test skew, tiny tasks, dispatch
  refusal and fallback; affine independence does not establish protocol progress.

Core already has checked custody/worker-return work and direct CFG fault-root
collection; build on that rather than duplicating analyses or scanning emitted C.
The study's C-output size control is not a Vive or feature-parity benchmark.
The minimum 2x whole-agent gate and application deployment goals remain open.

### Current Core handoffs and complete authoring cost

The [current target map](CORE_INTERFACE.md#current-core-targets-for-later-surface-admission)
records ordinary generic bindings, child/resident loans, joined scalar reads,
octet/original-byte storage, ordinary scan optimization and optional C value
results. Reuse Core's checked mechanisms when admitting the corresponding
Surface connectors; do not add speculative syntax or mirror Core analyses.
The existing S1–S6 order and independent resource histories remain in force.

The [complete provider edit study](authoring/provider-edits/README.md) now charges
all inspect/apply queries, normal export, Core admission, C emission and the O2
object, plus actual tool messages and disclosed contexts. It identifies repeated
provider queries as the main cost in its two small clients. The bounded next
experiment is [source-only final revalidation](authoring/provider-edits/RECHECK.md):
Core's own loader must reproduce the entire already-checked closure before any
facts are reused. Keep the full checked default until actual stale/transaction/
native controls and matched complete timing qualify a change. No persistent
cache or large compiled-query binary is selected by this absolute baseline.

Then return to useful larger clients and complete context/repair costs. Local
source compression, backend loop improvements and provider-query speed each
address a different part of the objective. None establishes the minimum
whole-agent gate or full deployment parity. An optional value-result ABI trial
belongs after compatibility controls, including preserved pointer sentinels and
the value carrier's zero-on-false behavior; it must not silently replace the
current Surface host convention.

### Qualified facts and the next complete-task slice

The [facts/edit result](../docs/research/results/surface-custody-context/focused-facts-edit-summary.json)
now qualifies the twelve manual observations around six actual edits in both
Python modes. Keep historical receipts, current observations and edit preconditions
distinct; no public facts authority or static Core parity follows.

Next follow [complete maintenance costs](authoring/resources/focused-maintenance.md):
cheap complete-closure recount first, then a small arbitrary-candidate E05 grader
and separately frozen full/focused provider-metered development sessions. Reuse
the completed behavior/editor/delivery gates rather than repeating their campaigns.
Keep all teaching, context, failures and repairs, and improve the dominant measured
cost. This is S2/S3 development evidence; broad held-out acceptance remains open.

The [E05 grader](authoring/resources/maintenance/results/summary.json) now qualifies
the finite candidate conditions across their recorded revisions, including a
retained CRLF receiver failure. No model task has run. Separately, the next source
experiment should first use existing S-OWNER-012/R2 explicit keep/replace failure
bindings to remove repeated failure-close orchestration. Preserve success close,
error-zero/close-error policy, post-consumption guards, exact owner/shadow identity
and pending-trap cleanup. Count full providers and concise Core helpers; keep the
old fixtures unchanged. E04 ordering, E06 acquisition remapping and lossless Both
are counterexamples to a universal keep/replace rewrite, not feature deletions.
No new grammar or import-facade project is needed for this first comparison.

### Counted-policy result and the next useful client

[Explicit cleanup bindings](authoring/resources/using-count/results/summary.json)
now remove87 source tokens while preserving seven literal histories per policy
in Source/handwritten Core on Reference and native O2. The208-command flow and
wrong-policy/default-regression controls pass. No new syntax or ABI was needed;
provider-inclusive500/501 tokens still miss the minimum floor.

Move to a distinct bounded byte-record validator/filter using the existing
read-only connector and nested helper windows. Freeze independent errors, skip/
accept policy and counts/totals before client implementation. Start with existing
while and a factored direct-Core control. Owner-free for×Bytes is one optional
S2 composition candidate: preserve one root, all bounds/return guards and full
graph preflight; retain Words/resources/host/import mixtures outside the slice.
Review both specs/compatibility before changing its current S_VIEW refusal.
S1–S7 order and whole-task/compile/deployment gates remain unchanged.

The standalone Count×Bytes intersection is now implemented at `f2d8dde47` and
passes its separate real-provider/Reference/native gate at `4b67137d0`: 345
commands, 28 Reference and 168 native observations, all 39 outputs retired.
The [bounded guide](tests/count-iteration/bytes/README.md) preserves the frozen
packet, explicit old-refusal adoption and exact Core docs-only build review.
Downloaded evidence checks now pass for all 885+14 retained members. The normal
context/body-edit transaction also passes at `078fe6627`: 54 ordinary calls,
ten refusals and one actual edited-path Reference/six-native reuse. Preserve
the first diagnostic-placement failure; all 425+9 normal-tool evidence members
now restore exactly and their downloaded recount passes. Return to the E05
complete maintenance-cost diagnostic after its own grader,
body-publication and accounting readiness. Freeze all four supplied-context
packets/settings before requests; no general retrieval or static-parity claim.
The qualified pattern byte client
still uses 458 tokens with the provider versus774/776 Core, missing the floor;
cosmetic naming is not the next mechanism.
Preserve the original controls and measure useful task costs before adding
syntax solely to improve this one source row.

### Pattern composition checkpoint and next body-level step

The separate-function [pattern/scope qualification](tests/pattern-scope-composition/results/followups-summary.json)
now passes its normal runtime, optimized product correspondence, ordinary
CLI/edit in both Python modes, and the distinct module/actual-edited-file
runtime. Preserve the original 20-case packet and all producing revisions.
The [complete source-form screen](tests/pattern-scope-composition/SOURCE-COST.md)
removes 27 tokens, about 8% of Source or 4.5% with its provider. Both forms are
Surface; this does not pass direct-Core or whole-agent minimum 2× acceptance.
The completed E05 study remains negative. Do not repeat its passing tiny task.

The same-function candidate described above now passes its bounded optimized
runtime, normal product correspondence, ordinary editor and actual edited-file
execution. Preserve those completed producing revisions instead of rerunning
them as unfinished prerequisites. Internal authored-origin work is next; broader
language admission stays a separate decision.

A later candidate should avoid replacing the current one-pattern limit with an
arbitrary permanent two-pattern ceiling. Investigate immediate-block composition
under existing cumulative budgets, including a third-pattern discriminator,
ordinary duplicate/error priority, unique fresh origins, exact custody, terminal
mismatch fallbacks and every downstream depth/materialization limit. A new
adoption must preserve the older refusal records and distinguish earlier
validated pattern fallbacks from the still-excluded ordinary taking prefix.

Faithful authored-origin/custody facts for already delivered scope/pattern code
may reduce real repair work more than another small syntax reduction. Freeze
manual entry/declaration identities first, map only to fresh final checked
Bindings and keep synthetic outcome/trap edges unavailable. Prospective planning
callbacks, spans or printed names cannot supply public authority. Existing
captured-compiler, full16KiB delivery, provider freshness and actual edited-runtime
gates remain prerequisites. Neither direction is selected production syntax or
a public fact/edit permission. Choose it from a useful client task and fair
complete costs; do not infer the minimum2× result from either proposal.

The internal origin producer, recovery behavior and sixteen captured positives
are now separately qualified; see [STATE.md](STATE.md) for their producing pins.
The [ordinary fault subset](tests/context/scope-origins/captured/ordinary/results/summary.json)
now passes its 42 target actors and 630 separately counted saved-reader calls at
`e1bc3c1c9`, with exact release restore and original/restored saved inspection.
Preserve the first partial calibration failure and source-derived repairs.
The trusted variants, original late workers and eight new current-parser
positives now have separate retained results in [STATE.md](STATE.md). Keep their
pins and scopes distinct; broader causal groups remain open. The private
[owned inspection join](tests/context/custody-inspection/README.md), published at
`23276d3be`, now connects whole-Source checking, owned Git per-body/interface IDs,
the immutable provider pair, complete worker admission and final freshness.
Eleven preplanned methods and 163 affected methods pass per Python mode with
simulated external work. The request-owned runner's separately retained real
success gate is complete. The separate real host/provider/worker/final-refresh
gate now passes at `9b3d24229`, with four calls, three admitted workers and eight
actual host snapshot returns. All 136 retained members restore and saved-inspect;
do not replay that completed gate. The additive immutable historical evidence
carrier at `6ca5960d0` passes eight new independent methods, the unchanged eleven
and 118 focused component methods per Python mode. That carrier has component
evidence; the earlier real run did not exercise it.

The development sequence is internal real-join qualification, then bounded
focused/reference presentation, then the first compact public opt-in. Expanded
inspection stays useful for internal evidence and explicit diagnostic retrieval;
a temporary public default repeating that provenance is unnecessary. This is a
sequencing decision, not a public schema, syntax or basis freeze. One proposed
`--custody-selection` option can imply context and the fixed selected route;
redundant flags establish no measured gain. Existing commands without the option
and writer `--expect` remain unchanged.

The next private implementation follows the frozen
[bounded historical capsule contract](tests/context/custody-capsule/CONTRACT.md)
and [nine independent case groups](tests/context/custody-capsule/CASES.json).
Keep complete owned host evidence and exact W, task-scoped historical references,
unchanged 16/32/16 KiB wire/capsule/focus ceilings and 1 MiB/128-object storage.
Require compact roundtrip, explicit overflow refusal and confirmed host sync for
disk publication; preserve uncertain post-replace bytes without claiming rollback.
The private codec now passes three exact prepare goldens and nine independent
methods per mode, with 53 recorded refusals and no guarded effects. Its maintained
test block is unchanged; three post-review durability controls also pass, and
the final focused group has 130 methods per mode. Keep those
synthetic storage controls separate from the next real FileStore/reopen and
post-replace sync gate, and from the later actual inspection-to-capsule route.
No public route or whole-agent cost result follows from this component evidence.

Before public exposure, select a
[trusted relocatable producer/query installation](../docs/research/trusted-tool-installations.md).
Machine-local `865b`/`720751`/`94f` paths or offered configuration cannot supply
that authority. Freeze complete source/host-interface/context/evidence association
and retrieval/lifetime/readback rules. The existing v0 focused receipt does not
retain that whole host observation and cannot be relabeled as the new contract.
Preserve complete internal interface and worker validation. Bounded storage may
succeed losslessly or return an explicit presentation-unavailable result before
facts/basis escape; do not silently raise limits, truncate or substitute a hash
for required retained bytes. Review and freeze the public cap/error/schema in both
specifications before its implementation. Selected live worker-failure policies remain separate;
an arbitrary failed frame cannot become an invented public custody diagnosis.

Keep [nested request cancellation](../docs/research/query-cancellation-ownership.md)
separate under [#329](https://github.com/vive-code-lang/vive/issues/329): worker-group
cleanup does not settle a query in another session. Then test actual edited bodies
and complete failure-inclusive costs, including setup, displayed replies, retrieval,
reinspection and repairs. Private controls, fewer flags and compact historical
replies do not establish the minimum 2× result.

The small [existing-propagation candidate](tests/context/scoped-recovery/contraction/README.md)
is a later, informed syntax cleanup: its offline worker-body proxy is 82→62
tokens in two encodings, while complete source plus provider still misses the
minimum 2× gate. Qualify its ordinary admission and original error-zero,
consumed-owner and payload-guard histories before using it in an edit study.
It adds no grammar and does not replace the current fault/tool priority.

### Reusable byte libraries after CRC composition

The [retained Core/Surface study](../benchmarks/results/2026-11-12-surface-core/README.md)
at0aeafc5fd finds same-algorithm CRC parity on its M5 Max workloads, while
optimized portable/accelerated library routes are materially faster than the
bit recurrence. Source wrappers track their Core counterparts. Do not compare
different algorithm/provider arms as language-wide wins, infer object savings
from shorter emitted C, or interpret noise between identical products as a win.
The exact-shift study supplies no measured reason for a new IR opcode.

Bounded Bytes module reuse, static forwarding, whole-root mutable byte calls
and call-local mutable windows have passed their separate finite gates; see
[STATE.md](STATE.md) and the linked fixture guides. Preserve their original
refusals, explicit adoptions, failed attempts and independently retained evidence.

[Readonly reborrows](tests/libraries/byte-reborrows/README.md) and
[mutable byte modules](tests/libraries/mutable-byte-modules/README.md) now retain
separate runtime/tool receipts. Parent edit authority remains distinct from
readonly argument facts; actual readonly provider adapters/helper frames reject
forged metadata at final Core admission. The [Source-test erratum](tests/libraries/mutable-byte-modules/ERRATUM.md)
withdraws the masked eight-method pass claim and records the separately corrected
original-scope replay. Preserve its original failed logs.

[Static mutable forwarding](tests/libraries/mutable-byte-forwarding/README.md)
now derives exact target modes and unbound canonical signatures. Complete current
original/Linked authority remains; no Core ABI, generic lifetime system or new
readonly Result prototype is selected. Its normal tool/context/edit histories and durable receipts are retained.
[Provider Words windows](tests/libraries/word-spans/windows/README.md) also pass
their separate full-flow and tool gates. The [helper slice](tests/libraries/word-spans/helpers/README.md)
uses actual retained Core frames for readonly Words calls, preserving nested
geometry, argument order and one-to-four-word copyable outputs. Its independent
Core and both Source runtime routes, component/spec integration and normal
tool histories pass. Its955-member helper evidence is retained. The [two-module Words slice](tests/libraries/word-spans/modules/README.md)
now passes finite runtime and Source/spec gates using explicit wrappers, complete
original/current authority and unchanged provider/helper lowering. Whole-root
imports remain controls; no new numerical holdouts/Core baseline are claimed.
Normal module tools and530-member evidence now pass their separate gates.
[Whole-root Words forwarding](tests/libraries/word-spans/forwarding/README.md) now
passes its alias/explicit runtime, Source/authority, normal tool and1927-member
retention gates. Keep the original authority failures and additive scalar
compatibility control separate. [Static Words window-library aliases](tests/libraries/word-spans/window-forwarding/README.md)
now pass focused Source and actual alias/explicit Reference/native qualification
under exact two-module authority and unchanged window lowering. The independent
freeze and exact F13/R10 adoption precede compiler edits; historical packets stay
unchanged. Normal public tools and immutable evidence retention are next. Complete whole-agent costs and broader resource/concurrency remain open. Local source counts and reused
effects do not establish minimum whole-agent efficiency or deployment performance.
