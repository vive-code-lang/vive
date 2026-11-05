# Failure cleanup across a custody-preserving loop

**Qualified internal experiment; normal admission unchanged.** Paired contract78 admits
private-module failure scopes and still rejects marked loops. The internal
standalone `probe(..., experimental_loops=True)` composes existing scope
expansion with ordinary loop custody checking; no CLI/module gate changes.

The existing [retained-reader loop corpus](../../loops/README.md) already admits
ordinary loops whose continuing edges preserve the same live owner bindings.
The failure-scope expander separately handles statement propagation and explicit
error returns. Test their composition before inventing another loop syntax or
relaxing custody rules.

## First bounded profile

Acquire the marked reader **before** entering a loop. Conditions, back edges,
break and continue preserve its exact binding, and every ordinary successful
exit still consumes it explicitly. A statement-level read refusal may finalize
the marked owner and return an exact error from inside the loop. `keep` preserves
that error; `replace` chooses the finalizer's admitted error. Invalid read/error
payloads remain modeled traps, including when an ordinary error would be ignored.

Do not admit acquisition/owner transitions inside the loop, incoming marked
owners, ownership replacement, pending duties, mixed policies or general stored
linear outcomes. Preserve the two-live-owner bound and all source/expansion/frame
budgets. A loop can still fail to terminate; this profile does not prove progress,
deadlock freedom, external completion or cleanup after native faults.

## Independent expectations before implementation

The [source](reader.vive.in) is the explicit single-owner experiment. The
[policy table](cases.json) uses all twenty existing literal reader histories,
including zero iterations, three reads, continue/break, condition/body/payload
traps, early return and cleanup error zero. Events, provider inputs, physical
file identity, exactly one finalization and no remaining liveness must stay
identical to each named baseline. This is a new scalar-result policy projection,
not a replacement for the older Report oracle or a fresh execution result.

The [explicit keep](manual-keep.vive) and [explicit replace](manual-replace.vive)
controls keep the older retained-reader helper and spell out their result join.
They use ordinary admitted source, without failure markers or a new checker.
The [physical observer](observer.c) retains the baseline's real temporary file,
handle validation, read/close events, finalization count and liveness check;
only its closed export changes from Report to scalar Result. These files are
frozen before the loop-expansion implementation and its qualification receiver.

The both-error history distinguishes the policies: read error zero plus cleanup
error nine returns Err(0) under `keep` and Err(9) under `replace`, with the same
read/close events. Trap outputs remain unpublished. Acquiring refusal finalizes
nothing. An early consuming return must not remove cleanup from the separate
zero-iteration condition/body path.

Use explicit manual Surface/Core cleanup as controls. Require actual Core
admission, separately scripted Reference and real-file native O0/O2/fatal
sanitizers. Preserve the older wrong-break control and add an admitted wrong
cleanup policy. Include malformed returned cleanup errors and authored-name
collisions. Native faults, async cleanup and whole-agent costs remain separate.

## Implementation review before any gate

Start behind a separate internal entry, leaving normal admission unchanged.
Reuse the existing loop custody walk and scope expansion, then run complete
ordinary typing/custody again. Preserve per-iteration scalar lifetimes, each
branch's original owner stack, evaluation order and zero-iteration trap cleanup.
Do not derive expectations from emitted code or change an oracle to fit it.

The first implementation allows one marked acquisition per loop-bearing
function, outside loops. The qualified client acquires before entering its loop.
Markers inside loops remain refused. Both parsed
planning and complete ordinary rechecking use the existing custody walk; no
planning callback survives in the result. Public resources and imports are
outside this standalone probe. This deliberately narrow experiment leaves the
existing two-owner non-loop profile and all module admission unchanged.

Review conclusion for paired contract78: Surface S-OWNER-012 continues to
exclude marked loops in normal loading, and Core's existing calls/control flow
carry the experimental emission without new instructions or ABI changes. No
normative spec/manifest/source-lock change is justified by this internal probe;
public promotion still requires the paired review and execution gates below.

Both paired specifications and VC-003/004/011/015/018/019 need review before
public admission. Existing Core calls/control flow should suffice; an apparent
need to erase a duty is a rejected design, not a backend shortcut. Measure
complete client/provider/context costs against equally capable Core controls;
passing these finite histories does not establish the minimum 2x token gate.

## Explicit controls qualified before expansion

Committed receiver `506bcb17`, with Core tools built at `941e81a7`, passes all
**80 Reference / 240 native observations**. These are the two explicit policies,
both emitters, twenty literal histories and native O0/O2/fatal sanitizers.
Both future marked-loop sources still refuse through the actual normal command.
Six admitted opposite-policy comparisons preserve identical events and custody
while distinguishing error zero from cleanup error nine.

The [complete process receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/explicit-controls.json)
retain the actual CLI emission, Core admissions, compiler flags and raw output.
Missing histories, changed events/results, erased admission/emission and weakened
sanitizers fail their independent evidence checks. Reference models read positions;
the native observer separately checks physical file identity and settlement.
This qualifies the controls, not the proposed failure-scope loop implementation.

Four [malformed-error holdouts](malformed-cleanup.json) are frozen separately
before loop expansion: ignored cleanup error 64 beside primary error zero,
zero-iteration cleanup, a body trap followed by malformed cleanup and an invalid
acquisition error. Code permits only 0..63. Both policies must trap, preserve
caller output sentinels and retain exact physical settlement; acquisition refusal
still finalizes nothing. These are later explicit-control holdouts, not part of
the original twenty reader histories or the 80/240 qualification above.

The explicit sources also pass these holdouts: receiver `05acd334`, unchanged
Core tools `941e81a7`, **16 Reference / 48 native observations**. The separate
[complete receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/malformed-controls.json)
preserve all four traps for both policies/emitters and all native modes. These
results exercise explicit cleanup before the expansion qualification below.

## Internal expansion qualification

Receiver and rebuilt Core tools `5a33470d` pass the same **80 Reference / 240
native observations** for the new scope expansion. The later malformed-error
suite independently adds **16 / 48**. Both policies, both emitters and all native
O0/O2/fatal sanitizer modes preserve the original literal values, error zero,
events, exact finalization and untouched trap outputs. Two actual normal commands
in each suite still reject the marked-loop sources.

| Record | What actually ran |
| --- | --- |
| [Original histories](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/internal-scope.json) | Separate experimental source process, actual Core declarations/checker/export, scripted Reference and physical files |
| [Malformed errors](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/internal-malformed.json) | Invalid error 64 still traps under both policies, including when `keep` would discard an ordinary cleanup error |

The records intern repeated declaration replies, captured source, maps and
metadata losslessly. Expanding them reconstructs every command and observation:
3,565,288 → 627,215 bytes and 896,731 → 250,875 bytes. Missing source, ordinary
rechecking, required queries, runtime observations, source maps, fatal sanitizers
or default-gate refusals fail evidence validation. This is record compaction,
not a compiler or deployment-size result.

The first preflight refused the old `941e81a7` Core-tree pin after the paired
spec files changed; no program execution was counted. Core tools were rebuilt
at `5a33470d` before these fresh qualified runs. Historical explicit controls
keep their own pins. All 829 existing units pass at the implementation step;
the new receipts have separate corruption/roundtrip checks. General imports,
two marked owners across a loop, native faults and async cleanup remain excluded.

At `d037196f`, the older admitted wrong-break edit is applied to this new source.
It passes actual Core admission and produces 5 rather than the independently
intended 2 in **4 Reference / 12 native observations**. Both policies and
emitters retain exactly the intended read/close events, one finalization and no
live handle. The [separate mutation record](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/wrong-break.json)
therefore detects a value error that type/cleanup checks alone cannot reject.
These are deliberately wrong-program observations, not additional correct-client
cases. Existing native faults, async, token and public-admission limits remain.

## Reconciliation after Core disposal proofs

Core integration `0213c9b9` is preserved at `949d8d96`, including the generic
disposal proofs and reviewed 643-source lock at `70e77192`. Surface/compiler/tool
sources are unchanged. Rebuilt Core tools at that merge and receiver `e837ac2d`
pass **116 actual admissions, 116 identical declaration snapshots and 16
byte-identical retained C exports**. The [separate receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/core-reconciliation.json)
joins every original command and source pin. It does not reexecute the original
runtime observations or replace Core's independent proof audit. All 833 units
pass, and paired contract78 remains unchanged with 643 reviewed sources.

The later foreign-slot/parameter split and signed-field update through `dadec057`
are preserved at `06c87849`, with 645 reviewed sources at `1469b92c`. Rebuilt
tools at that merge repeat all **116 admissions / 116 identical declaration
snapshots / 16 exact C exports**; the [new receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/foreign-reconciliation.json)
keeps this source distinct from the earlier proof merge and runtime runs.
Latest focused evidence checks pass all seven groups; the last full suite has
833 passing units. Normal marked loops and paired contract78 remain unchanged.
