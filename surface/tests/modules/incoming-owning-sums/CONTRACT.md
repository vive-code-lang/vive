# Move a stored writer outcome into a consumer

The [current client and replay](../../match-return-arms/OWNING-COMPOSITION.md)
use the thirteen histories recorded here. Run
`python3 -m unittest surface.tests.component.test_incoming_owning_sums`
to check a local move before the transfer. A move makes the old name
vacant even if the selected arm contains only a scalar.

## Earlier qualification

The original notes, profiles and [draft fixtures](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/incoming-owning-sums)
follow.

The original packet was frozen before implementation at `2ab9bd5d3`. Its first
admission at `dad055b34` preserved a control preparation failure: imported Code
requires explicit conversion to local Score (`S_TYPE`, wrapper exit 2). The
candidate refused at the intended incoming-outcome guard (`S_UNSUPPORTED`,
wrapper exit 2). Both fixtures now convert their three root error-code returns
with `Score(code)`; expected values, events and policy are unchanged. The original
source and receipt remain retained; corrected admission at `1e0dff852` passes five control commands and three
expected candidate refusals (receiver exit 0). No stable
feature/error ID is reserved.
Suggested future subject: `test(surface): freeze incoming owning-sum consumers`.

`candidate.vive` privately takes the actual existing stored nominal
`writer_contract.WriteState`. Each arm carries exactly one ordinary owner and
zero/one scalar Code. This is the WriteReport role, not a new alias or layout.
The helper has explicit take, scalar extras, and scalar Result output. Its public
root remains scalar. Do not reopen delivered private product-Result consumers
(#431), change the provider contract, or admit native owning parameters.

`control.vive` is equally factored: one private scalar-Result settlement helper
in each treatment. The control consumes Dirty and stores/matches the outcome
inside that helper; the candidate caller stores the same outcome before passing
it to its helper. The match policy, guard location relative to the match, exact
terminal calls and output mapping are identical. Neither duplicates policy or
retries/replays/resolves. This control currently uses existing mechanisms; its
admission is a frozen expectation, not an observed pass.

## Bounded implementation and qualification

The Surface gate now recognizes exactly one explicit private `take` input of an
already checked stored named outcome. Each alternative has one ordinary resource
with an existing finalizer and at most one scalar. Extra parameters and output
are explicitly scalar (or scalar Result output). The provider mapping is required
after preparation; a same-layout nominal is not interchangeable. Existing
destructive matching, transfer and selected trap cleanup perform the work.
Public/native owning entry, inferred carriers, extra owners, nested products and
new finalizer authority remain excluded. These are implementation conditions;
the finite qualification below records the implemented target results.

## Materialization and current-versus-proposed admission

Create fresh candidate/control directories. Copy respective Source file as
client.vive and use the unchanged CONTRACT from
`surface/tests/modules/public-owning-contracts/sources.py` as writer_contract.vive
(using its existing materialize helper is sufficient). The unchanged native
provider is `surface/tests/resources/buffered-writer/uncertainty/provider.vive`.
No new provider operation, default, finalizer, layout or owner representation.

Frozen pre-implementation expectations:

- Current standalone candidate: refuse explicit incoming w.WriteState, currently
  S_UNSUPPORTED / "owning outcome parameters require a separate Source carrier
  profile". Save the first real diagnostic; a different earlier error is a failed
  preparation/admission observation to investigate, not permission to relabel.
- Current standalone control: admit. It is unrun; preserve any actual refusal.
- Proposed candidate: admit only private, explicit one-take stored named sum,
  each alternative exactly one ordinary owner, scalar value extras, scalar or
  scalar-Result output. Exact provider ownerTypes/nominal/finalizer origins stay.
- NEIGHBORS.json freezes semantic refusals separately from today's masking outer
  guard. It does not fabricate eventual diagnostic IDs. A carrier rename is a
  move; only reusing its old name or consuming it twice is the no-copy violation.
- Source API/context may show the closed public contract; no private finalizer
  invocation or provider rebinding authority. Native owning helper entry refuses;
  exact early private-visibility versus Source-only interception is not frozen.
  Retain existing private-finalizer/wrong-nominal/foreign-binding tests unchanged.

## Independent behaviors and causal limits

EXPECTATIONS.json contains complete literal native outputs (all actor fields,
bytes, event sequence, custody/states, counts, raw output) and scalar Reference
outputs. These were authored from the operation contracts/file protocol before
implementation or execution, not from emitted Core or observed compiler output.
No runner should recompute expected results from actual target outputs.

The first six cases reuse all six retained writer stimuli/actor scenarios; they
are a new explicit discard/release policy, not the original retry/resolve scores.
Scenario1 deliberately discards pending33 after sink17. Scenario5 deliberately
ignores available confirmation and releases Uncertain. Four different Unknown
histories retain different file effects even where the scalar result is zero.
Scenario4's release Err7 consumes the owner once and is represented by successful
root scalar7; it is not an ordinary Core trap/refusal and never repeats cleanup.
The unchanged actor has no close/discard Err7 stimulus: do not claim those native
cases. Extra scripted terminal errors require separately frozen future contexts.

Six additive contexts use the selected Clean/Dirty/Uncertain paths: gate1 before
match, and gate1 after match. They publish no scalar word, retain987654321 and
invoke only the exact selected finalizer once. Body placement is known from the
recipe; no independent helper-entry marker is observed or claimed. Guard failure
before match must clean the envelope's selected owner; after match must clean the
selected payload, never both envelope and payload. No retry/resolve/new write.

The thirteenth context is existing malformed Code64, actor scenario8. Candidate
`report := w.flush_outcome(dirty)` must validate selected Code before `settle`:
its release is caller provider-result cleanup, NOT evidence of helper entry or
helper-owned guard cleanup. The control performs the same result validation in
its own helper. Both publish false/[], preserve sentinel, release Uncertain once,
write no bytes and never clean old Dirty. This is same observable effect despite
different causal location. Do not call this an incoming-helper payload defense.

## Frozen qualification recipe (not executed)

Use fresh absolute output, pinned full HEAD and explicit absolute Lake/system CC.
Guard prebuilt tools and tracked source/input identities; record every argv,
actual exit/stdout/stderr, partial receipts and first failure. Do not rebuild
Core/Surface or silently refresh evidence during the gate.

For each treatment, initial API/emit admission uses existing commands:

```sh
surface/vive api WORK/client.vive --entry run --core-library PROVIDER --core-query compiled --lake LAKE
surface/vive emit-core-export WORK/client.vive --entry run --calls MODE --core-library PROVIDER --core-query compiled --lake LAKE --output PROGRAM
core/.lake/build/bin/vive check PROGRAM
```

After the implementation checkpoint admits both treatments, for inline/shared:

1. For each of13 frozen contexts, materialize scripted provider with existing
   uncertainty/model.py source(actions, **model_flags), then emit/check Core and
   run existing HostReference.lean at surface_export with four exact inputs.
   Require exact expected_reference, including0 held elements. Scripted Reference
   proves only those observable scalar/liveness results, not native file effects.
2. Emit once per treatment/call mode using unchanged native provider; nativeC
   export surface_export as vive_writer_run with explicit trust grant to that
   declaring provider. Missing grant must refuse independently. Check actual
   prototype is bool plus4 uint64_t and output pointer before host linkage.
3. Compile generated C against unchanged writer_actor.c/header and host.c using
   system CC at O0/O2. Call the existing host as BINARY SCENARIO a b post gate.
   Compare the ENTIRE expected_native object, not only scalar score or empty heap.
   No entry markers or new native actor scenario. Verify host exit0 separately.
4. Retire only the eight owned ELF executables after their last consumers,
   preserving reports, first failures and source fixtures. No Rust/Cargo build.

Completed proposed matrix would be52 Reference +104 native observations over13
reused/additive contexts, two treatments and two call modes/O0/O2. These are
prospective counts, not passes or156 new independent histories. API, negative
profiles, grants and Core admission have separate command/status receipts.
Source-only snapshot/edit freshness and normal-edit carrier authoring remain
separate obligations; this packet makes no edit/native-theorem/task-cost/2x claim.

## Qualified execution

At source `c1db618195c75b2722138f6a0eb7bdeb60e0c4d0` and tools
`7e9e230ade5a6457d5539c509aa7cc00a584656a`, the receiver and supervisor exit 0:
288 commands have expected statuses (284 zero, four missing-grant refusals), with
52 Reference and 104 full native observations over the same 13 contexts. Both
call strategies and native O0/O2 are covered. The focused 65-test ownership,
contract and existing product/Result suite separately exits 0. Eight owned native
executables were retired after their consumers (245,760 allocated bytes).

Preserve the original control Code/Score preparation failure; the corrected
baseline at `1e0dff852` passes five control commands and three intended candidate
refusals. The first focused run failed one obsolete incoming-refusal assertion;
its replacement accepts the private helper and still refuses its public form.
The first runtime launch used an incorrectly entered Git revision and refused
before any target command; the corrected launch obtains its pins from Git/build
metadata. None of these earlier receipts is relabeled as a passing run.

[Release/download/restore-verified evidence](../../../../docs/research/results/incoming-owning-sums-linux-20261117.json) preserves the
original and corrected receipts independently. Complete normal edit/freshness transactions,
agent costs, general incoming sums and native refinement remain separate gates.
