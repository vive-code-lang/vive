# Encapsulated resource modules

[The client](entry.vive) imports two modules. Each instantiates the
[lease policy](policy.vive) with its own private `Lease` and public `Report`.
Both use the same [file provider](../../resources/nested/library.vive).
The inner helper consumes the second lease and retains the first.
If a conversion refuses before transfer, the worker still settles the live
lease. The caller’s unrelated `read` and `finish` functions cannot intercept
that work. [The other client](clean.vive) omits the local namesakes.

From the repository root, run the checked example and the two replays.

```sh
./vive check surface/tests/modules/resources/observe.vive
python3 -m unittest surface.tests.component.test_resource_modules
python3 surface/tests/modules/resources/replay.py
python3 surface/tests/modules/resources/replay.py --migrated
```

The default replay uses the hand-authored workers. The last command
[migrates](../../../../docs/migration.md) the draft clients and provider
before running the same [42 histories](../../resources/nested/cases.json).
Each replay covers both roots and both exported entries. The scripted
provider checks modeled outcomes and release. The original
[C observer](../../resources/nested/observer.c) opens two temporary files
and checks events, finalizations, live handles and untouched words on
refusal at O0, O2 and with address and undefined-behavior sanitizers.
Set `CC` to choose a compiler. These finite comparisons do not prove
equivalence between the scripted and physical providers.

## Historical qualification

The original [draft clients](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/resources)
preserve the earlier gates, rejection recipes and commands described below.
Public owner parameters are now allowed. The component tests check that
explicitly exporting both workers’ private resource declarations still
leaves their types distinct.

Source checking and both emitters are qualified at `8be685ad`, using Core tools
built from `a83ac44d`. The [complete evidence](../../../../docs/spec/results/surface-resource-modules.json)
reuses the unchanged [42-case nested-owner oracle](../../resources/nested/cases.json)
and its independent physical-file observer. No expected output comes from the
Surface compiler. Both root variants and both public entries must preserve every
literal word, event, close count, live-handle state and trapped-output sentinel.

The first boundary exposes public scalar inputs and copyable outcome results.
Resource declarations, owner parameters, provider prototypes and finalizers stay
private to their defining Surface module. Both modules deliberately declare
`Lease`, `finish` and the same helper names. The entry shadows provider names
with unrelated scalar helpers; the clean root removes those shadows.

Canonical Surface identity and provider identity are different responsibilities.
Keep `worker.Lease` distinct from `mirror.Lease` in source checking. Bind each
private declaration by its original name to the one explicitly supplied, checked
Core library. Record the resolved provider procedure/type in the call plan;
generated cleanup must call that procedure, never an importer helper or a
Surface qualifier rendered as an unreviewed Core name. The existing public Core
query remains the authority: Surface visibility grants no private Core access.

The [refusal freeze](rejections.json) covers private access, public owners and
prototypes, nominally different reports, invalid unused bodies, missing provider
declarations and outer-first consumption. An omitted Core library must reject.
Keep the existing owner modes: at most two directly acquired live owners with
LIFO consumption, at most one retained owner parameter in a private helper, and
no transitive acquiring helper while any caller owner is live. Linking does not
widen these limits.
Imported owner-transition sums, public custody, borrowing, generic providers and
multiple Core libraries remain outside this first module boundary.

Require real Core admission and Reference/native execution under both call
strategies, Clang/GCC O0/O2/ASan+UBSan, with no sanitizer execution diagnostics.
Missing or wrong declaring-module foreign grants must reject with empty output.
An admitted wrong-physical-owner mutation must fail the independent value/event
oracle even when finalization counts stay correct. Physical provider faults and
cancellation retain their separate, unsupported guarantees.

Closed APIs must expose only public value contracts, while complete source
revisions include private dependencies. All loaded bodies are checked. Aliases
must not change nominal identity or provider binding. Context retrieval and
root-only edits retain their existing Core-validation/trust limits. The edit
writer has no provider argument and must refuse to certify or apply this graph;
read-only context accepts an explicit checked provider. A source revision does
not bind the external library or authorize foreign execution.

This boundary enables checked reuse; it is not a token-saving claim. A later
comparison must include all wrappers, declarations, provider source and the
strongest qualified handwritten Core control. Preserve the original single-file
resources and their source-pinned evidence, including the broader SSH catalogue.

Each compiler completed **336 Reference and 1,008 native observations** across
two roots, two entries and both call strategies. All 336 sanitizer execution
logs per compiler were empty. Ten located source refusals, a missing-provider
refusal, 16 absent/wrong host grants and the admitted wrong-owner mutation passed.
The evidence retains every literal observation and exact refusal transform:
`finish` is replaced at all seven sites; outer-first consumption is inserted at
both inner-consumption sites. The live-caller/acquiring-wrapper holdout is a
separate source unit, not an eleventh frozen runtime refusal.

The [six import-free emission comparisons](../../../../docs/spec/results/surface-resource-module-emissions.json)
remain byte-identical to `18994e03`; this is compatibility inspection, not another
native run. Public custody, imported transitions and arbitrary foreign faults
remain unsupported.
