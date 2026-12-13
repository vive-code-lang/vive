# Failure scopes in private resource modules

[The entry module](entry.vive) imports two workers with the same domain
and helper names. They specialize one [cleanup policy](policy.vive).
Each settles the second owner before the first. The
[replacing worker](worker.vive) reports the last cleanup error.
The [other worker](mirror.vive) keeps the earlier error, including zero.
Both validate the finalizer’s reply. If the reply is out of range, the
caller still releases its remaining owner before refusing.

Before transferring an owner to a consumer, the worker writes
`on fail fail` to stop the previous handler from settling that owner a
second time. The enclosing caller still handles refusal of the worker.
See the [scalar observer](observe.vive) for the checked conversions,
case tag and payload returned to the C caller.

Run from the repository root with the Core tools built.

```sh
./vive check surface/tests/resources/failure-scope/modules/observe.vive
python3 -m unittest surface.tests.component.test_module_failure_scopes
python3 surface/tests/resources/failure-scope/modules/check.py
python3 surface/tests/resources/failure-scope/modules/check.py --migrated
```

The last command runs the [draft migration](../../../../../docs/migration.md)
on the original imported clients and their archived provider. Each replay
compares 35 replacement and 14 preservation histories with the same
[frozen expectations](cases.json). The scripted Reference provider checks
events, results, carrier allocations and release. The C observer measures
real descriptor order, allocation sizes and untouched outputs at O0, O2
and with address and undefined-behavior sanitizers. These finite comparisons
do not prove the two providers equivalent. Set `CC` to choose the compiler.

## Earlier scope syntax and qualification

The following commands and measurements belong to the draft revisions
cited below. The [last draft sources](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/resources/failure-scope/modules)
retain the earlier internal and normal admission tools.

**Normal admission is published in paired `5616ea4a`, contract78.** Private
resource implementations may use failure bindings behind closed copyable
wrappers. The [qualification receipts](#normal-candidate-qualification)
retain exact commands and source pins. Marked loops remain excluded.

The earlier internal experiment used a separate
`experimental_module_failure_scopes` loader option. Its standalone-only rule and
closed-gate receipts below describe those historical pins. Normal admission
reuses the same checker/expander; an internal profile label does not weaken it.

An imported library may expose a closed scalar wrapper whose private body uses
`using keep` or `using replace`. Its resources, Core bindings and finalizers
remain private to their defining Surface module. Root clients receive ordinary
copyable results, never hidden owners or permission to bind private operations.
The existing one-policy-per-function, two-live-owner, exact-error, both-exit
consumption and no-loop restrictions remain.

Canonical module linking must happen before scope expansion. Reuse the existing
typed planning phase and ordinary complete custody recheck; do not introduce a
second checker or a text-based finalizer lookup. Generated names must avoid all
loaded modules' authored names. Preserve source spans and canonical nominal
identities, including same-spelled types/finalizers in distinct modules.

## Frozen controls before implementation

The [case contract](cases.json) is prospective. Source examples come from the
already qualified standalone template, with explicit public scalar contracts
and a root forwarding wrapper. Preserve the original literal native and scripted
Reference histories in `../../stored-choice/lossless/cases.json`, the keep-policy
overrides and malformed-finalizer neighbors. Do not derive expected behavior
from emitted Core or the Surface checker.

Qualify both policies through inline/shared emission and a manual Core control:
35 replacement and 14 preservation histories per subject give **147 Reference /
441 native observations** across all three subjects. Native O0/O2/fatal
ASan+UBSan must check physical allocations/descriptors, events, unpublished trap
outputs and all cleanup causes. These are prospective counts, not results.

Before promotion, also check defining-module finalizers, a same-spelled decoy,
all-source hygiene, private API exposure, nominal mismatch, retaining-refusal
providers, unmarked incoming owners, mixed policies, unused invalid marker
bodies, final source drift, import retargets and source/expansion budgets.
An unused declaration is still checked. Root markers with ordinary imports need
the same explicit internal gate. Prospective overrides must not mutate disk.

Review VC-003/004/011/015/018/019 and both paired specs. This experiment emits
existing checked Core calls and transfers; Core's companion contract, instruction
set, ABI and host grants remain unchanged. Normal API/context/editor/CLI paths
must not gain admission from an internal profile label. Full-flow evidence and
paired review precede any public change. Preserve SSH and all other resource
families; this bounded synchronous profile does not implement general async
cleanup, native-fault recovery or the whole-agent minimum token gate.

## Internal loader checkpoint

The separate loader option now links canonical declarations before calling the
existing scope expansion and complete ordinary checker. Eight module controls
pass, alongside all 807 Surface units and paired-spec checks. The controls cover
both policies, private finalizers, names from every module, source origins,
normal/old-flag refusal, private access, nominal mismatch, unused invalid bodies,
retaining providers, incoming owners, source drift/retarget, prospective override
and global expansion/source limits. Actual Core/native execution is still the
qualification step at that source; those unit checks alone do not fulfill the
prospective execution counts.

## Executed qualification

Source/tools `dbc24cc0` pass all **147 Reference / 441 native observations**
through the actual module loader, generated Core, Core admission and both
emitters, alongside the independent manual Core control. Native runs use Clang
18 at O0, O2 and fatal ASan/UBSan. They retain exact physical allocations,
descriptor settlement, events and unpublished trap outputs. Reference uses the
existing finite scripted leaves, not the native OS provider.

The [complete record](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-scopes/qualification.json)
losslessly interns repeated declarations and source/mapping views, reducing
2,618,892 bytes to 620,576 while reconstructing every recorded field. The
validator compares all histories with the original literal expectations, checks
every source view and rejects missing runs, hidden bodies, wrong events,
weakened sanitizers and false public-admission labels. Compiler output remains
in the ignored artifact directory; export byte counts and actual command results
are retained in the record.

At `5822a51c`, two deliberately wrong authored policies also pass Core admission.
The [mutation record](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-scopes/wrong-policies.json)
checks both error zero and ordinary error two under failing cleanup. All four
scripted Reference and twelve native observations match the wrong policy's
existing literal oracle and disagree with the intended policy. Resource/event
observations remain exact. This demonstrates a behavioral distinction that
typing alone cannot establish. These extra controls are separate from 147/441.

A later ninth module holdout rejects an acquiring imported helper behind a
live caller owner. The current full suite passes 811 tests; paired-spec checks
retain 607 reviewed sources. The local atlas passes 378 pages / 66,355 links
and 24 focused Chromium theme/viewport layouts. These are selected reader
checks, not complete accessibility verification.

The optional read-only Opus 5.5 maximum-effort consultation timed out without
output; it supplies no review evidence. At that internal checkpoint, public
admission still needed paired review and actual normal API/context/CLI qualification. The module
experiment has no token-efficiency, general native-proof or async claim.

```sh
.venv/bin/python surface/tests/resources/failure-scope/modules/check.py \
  --lake /path/to/pinned/lake --core-tools-built-from REVIEWED_REVISION \
  --artifacts .local/module-failure-scopes/fresh-qualification
.venv/bin/python surface/tests/resources/failure-scope/modules/controls.py \
  --lake /path/to/pinned/lake --core-tools-built-from REVIEWED_CORE_BUILD \
  --artifacts .local/module-failure-scopes/fresh-controls
```

Build Core's `declarations`, `vive` and `nativeC` first. Qualification requires
the recorded source/tool revision and clean relevant source. Historical records
keep their original pins; a later rebuild does not refresh their results.

## Normal candidate qualification

The published normal profile uses the same linked expansion and complete ordinary
checker as the internal route. No Core instruction, word ABI or foreign grant
changes. Public-resource graphs, incoming owners, mixed policies and loops remain
outside this bounded profile. Paired `5616ea4a` records the rule and compatibility
mappings at contract78; no Core source-lock refresh was needed.

| Evidence | Scope |
| --- | --- |
| [Normal runtime](../../../../../docs/research/results/module-failure-scopes/normal-qualification.json) | 147 Reference / 441 native observations; both policies/emitters and manual Core, with real normal CLI emission |
| [Root edit](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-scopes/normal-edit-runtime.json) | 8 Reference / 24 native before/after observations; actual provider-bound inspect/apply/export |
| [Wrong policies](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-scopes/normal-wrong-policies.json) | 4 Reference / 12 native observations detect admitted mistakes through normal emission |
| [Normal tools](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-scopes/normal-tools.json) | 72 command/admission results, both query engines, root editing and private/unused/retarget/provider freshness |
| [Provider restoration](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-scopes/normal-provider-snapshots.json) | 87 Core/tool results; a valid retaining finalizer refuses between accepted original/restored providers |

The root edit's literal input `[0,1,255,11,0]` changes a successful result of
65,546 with ordered settlement into ordinary error zero before any acquisition.
Native observations verify zero allocations, opens, releases and events after
the edit. The scripted Reference provider checks its own frame/event model.
These are distinct finite observations, not a native-refinement theorem.

The first retaining-finalizer fixture reversed a Core move and failed Core
admission before reaching Surface. The corrected fixture at `5c61b605` passes
Core, then produces the intended `S_LIBRARY` refusal at `close_choice` without
overwriting exports. The failed attempt is not counted as a qualifying run.

The [independent relay packet](peer-relay/README.md) is Mogball's unchanged source,
eight-input tape, original Clang/GCC streams and portable receiver. It rejects
an acquiring helper behind a live owner through an alias and on one branch.
Closing the caller owner first admits; the success value is 775 with four
physical descriptors closed. Local normal replay matches both original streams.
The packet's original closed/default observations remain at `a6db753b`.

Existing qualification pins remain in each record. Later Core checker/stdlib
and import refactors require separate admission/artifact reconciliation, never
silent relabeling of old native results. Complete task-token, application-size,
async cleanup and production guarantees remain open.
