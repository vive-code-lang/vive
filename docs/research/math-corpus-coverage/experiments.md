# Bounded Core and Surface pilots

These pilots exercise possible improvements to Core and Surface. The early studies ask what a checked program can tell us about a byte access or an owner. Later studies test optimizer decisions, cached answers, signed arithmetic, and ways to help an agent repair a rejected edit. Each section names its control, revision and result. For the original hypotheses and decisions that would rule them out, see the [six proposals](proposals.md).

## Replay a pilot

Use the revision named in each pilot. The [draft-491 checkout](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42) contains the retired owner and lookup probes with their matching frontend.

From the repository root, use the [pinned Core toolchain](../../../core/README.md#try-it), Python 3.11 or newer, and a host Clang with its C headers and linker on `PATH`. The native controls below were developed on x86-64 Linux. Build the Lean imports once.

```sh
cd core
lake build +FrontendMain +SurfaceMain +NativeMain \
  +Vive.Surface.Authoring.OwnerOrigin +Vive.Core.Reference.WorkerExecution
```

Choose a script from the table and set `pilot` to its filename. Run the block from `core/`. Each script accepts the path to the Lean executable and uses temporary files for its own controls. Setting `LEAN_PATH` supplies the built imports while leaving the host Clang first on the shell’s search path. Running the whole script through `lake env` can select the Clang bundled with Lean, which may lack the headers needed to compile Vive’s generated C.

```sh
pilot=check_experiments.py
lean_bin="$(lean --print-prefix)/bin/lean"
imports=$(lake env printenv LEAN_PATH)
LEAN_PATH="$imports" python3 -B "../docs/research/math-corpus-coverage/$pilot" "$lean_bin"
```

The default script reports ten Core and nine Surface comparisons between reference and native execution. Append `core` or `surface` after `"$lean_bin"` to run one half. A successful replay of any script exits 0 and prints its observations. The recorded counts and timings below belong to their named revisions.

| Question | Script | Read the result |
| --- | --- | --- |
| Does each incoming branch have room for a four-byte read? Which argument supplied a returned owner? | [check_experiments.py](check_experiments.py) | [Branch and owner controls](#observed-results) |
| Which live owner blocks a transfer on a refusal path? | [check_refusal_evidence.py](check_refusal_evidence.py) | [Expand the diagnostic](#expand-a-refusal-diagnosis-without-choosing-a-repair) |
| Which destination writes are visible when grouped scatter refuses? | [check_commit_prefix.py](check_commit_prefix.py) | [Publication order](#observe-publication-around-a-grouped-scatter-refusal) |
| Which edits invalidate a previously computed answer? | [check_decision_receipt.py](check_decision_receipt.py) | [Decision reuse](#revalidate-a-closed-decision-receipt) |
| Which operations trap before a result can be narrowed? | [check_wide_arithmetic.py](check_wide_arithmetic.py) | [Wide arithmetic](#qualify-explicit-wide-arithmetic-at-the-boundary) |
| What happens to a failed lookup when an import points to a different module? | [check_lookup_refresh.py](check_lookup_refresh.py) | [Lookup refresh](#refresh-a-missing-surface-lookup-after-retargeting) |
| Does moving an expression preserve its value and the paths on which it runs? | [check_motion_placement.py](check_motion_placement.py) | [Loop motion](#validate-the-selected-core-motion-plan) |
| Does a lowered comparison agree with signed `>` on the original operands? | [check_signed_predicate.py](check_signed_predicate.py) | [Signed predicate](#qualify-a-signed-predicate-against-its-checked-export) and [shared frame proof](#prove-the-generated-shared-signed-reference-frame) |

The Surface editing experiments have their own fixtures, model trials and replay instructions. Start with [previewing a return](#preview-a-scalar-surface-return-without-executable-holes) for repair trials or [localizing failures](#localize-independent-surface-return-failures) for independent diagnostics.

## Frozen decision controls

| Pilot | Independent control | Expected observation |
| --- | --- | --- |
| Core | Branches feed one four-byte read using lengths 8 and 5 and indices 1 and 4. | Crossed pairing gives gaps 7 and 1; only the wide edge fits. With the specified 16-byte backing, the wide branch returns `33554432` and the short branch refuses without publishing. |
| Core | The same windows, now using indices 4 and 1. | Both incoming facts prove gap 4 on their own descriptors. Results are `2` and `67108864`; a truncated backing still refuses when opening the second window. |
| Core | One preexisting descriptor passes through both arms, or a later open replaces it in the same home. | Preservation agrees on one origin; replacement receives the replacing PC, never inherits the previous extent. |
| Core | Reachable backedge, opaque descriptor transfer, missing certificate or edge/graph budget exhaustion. | No unsupported or omitted edge can justify complete coverage. The production bounds decision remains unchanged. |
| Surface | An admitted private producer injects the `left` or `right` formal into named arms; the caller passes two different `Owner` bindings with identical layout and finalizer. | Querying the payload with the left actual gives `same-input` only in the left arm; the right arm gives `other-input` and identifies the right formal. Ordinary Core refusal has no payload. |
| Surface | An inner binding spells the same name as an outer binding, or a provider replaces the same physical home before injection. | Resolve the selected actual at its lexical use. Do not treat a shadow or replacement as continuation of the same duty. For unsupported reconstruction do not guess `same-input`. |
| Surface | The same constructor can carry either input duty, the request selects a scalar or an unrelated site, or the provider is opaque. | Do not claim a unique origin. A refusal code of zero or acquisition/argument failure never furnishes a fabricated payload or a caller retry right. |

The experiments cover bounded acyclic projections only. The Core body and selected access must be within the stated report budget. Surface can explain one owner field of a directly matched private stored result, or an immediately preceding checked binding of that result. The provider must establish exact identity through supported operations; split moves, opaque calls and representation rebuilding remain conservative unless separately qualified.

## Run the reports

To inspect one case from each of the first two pilots, [build the imports](#replay-a-pilot) and run both reports from `core/`. The first report returns `allFit: false` because the shorter span has only one byte left. The second reports `same-input` for the selected argument and payload field.

```sh
lake env lean --run -- FrontendMain.lean opt inspect \
  tests/integration/checked_optimizer/frontier.vive crossed \
  --through frontier --at bytes.read --json
lake env lean --run -- tools/OwnerOrigin.lean \
  ../surface/tests/context/owner-origin/source.vive \
  ../surface/tests/context/owner-origin/provider.vive run 18:28 20:21
```

Core reports the checked predecessor and outcome, reaching descriptor definition,
incoming and use-site SSA index coordinates, lower-bound gap, and the ordinary
optimizer decision. `complete` refers to origins and index coordinates, not the
availability of every gap: `null` means no certified lower bound. `allFit`
requires every reported edge to be known and fit. Unhandled writes erase the
affected origin; cycles or calls on the selected predecessor slice or an
exceeded budget withhold the whole observation. Acyclic cleanup blocks can
appear after their successors in PC order. Named SSA parameters use the
checked edge arguments, not the physical slot at a predecessor. When an
index is a literal, the certificate measures the gap from zero and includes
the literal offset in `requiredGap`. The report never feeds code generation.

Surface expects 1-based positions of the authored actual use and payload
declaration. `same-input` and `other-input` are exact relationships among
the taking actual, Core formal, successful constructor field, and nominal
finalizer. An unknown route, changed constructor or ambiguous origin yields
`unsupported` when it prevents that exact answer. Ordinary Core refusal has no
payload, even when a success constructor happens to be named `Refused`.
The `sourceSnapshot` and `providerSnapshot` digests name the captured closures;
disk rechecks do not make a read-only report an atomic edit or a currentness
guarantee for future use. The query grants no retry or disposal permission.

## Observed results

On November 26, 2026, the focused `check_experiments.py` replay exited 0 on
main base `bc9f33699` plus these pilots, using pinned Lean 4.19.0 and Clang
18.1.8 on x86-64 Linux. The Lean module replay built current changed and
transitively affected modules and reused only unchanged checked imports.
The native checks used generated C and an independent expected result.

| Pilot | Observed | Decision |
| --- | --- | --- |
| Core | Crossed edges guaranteed 7 and 1 bytes; matching edges both guaranteed 4. Reopening the same home replaced the descriptor and lost the eight-byte fit. The shared descriptor retained it. Missing facts, both cycle shapes and nine-edge fan-in furnished no all-edge proof. Ten Reference/native comparisons agreed, with difference bounds enabled and disabled. | The ordinary optimizer already proves the matching case and keeps the crossed check. Keep the report for diagnosis; no new guard-elision rule is justified by these controls. |
| Surface | The query distinguished another named input from the selected one even when both used the same carrier and finalizer. It withheld claims for a rebuilt owner, competing same-tag paths, an opaque call, and unrelated or nonadjacent selectors. Nine Reference/native comparisons agreed, including the successful `Refused` arm, physical refusal without publication, acquisition `Err(0)`, and a same-valued replacement. | Keep the query. Scalar observations do not establish native terminal order, and no independent repair comparison has justified `from` syntax. |

These are finite behavioral checks. No new grammar, ABI, language admission,
optimizer selection, native refinement theorem, or performance claim.

## Expand a refusal diagnosis without choosing a repair

The standalone `OwnerRefusal.lean` query opts in to evidence from the
existing checker. It recognizes a direct checked provider call's ordinary
scalar-error `Err` arm and a blocked one-owner transfer to the exact
nominal finalizer. The compact reply names the authored use, expected
formal, chosen owner, innermost held owner, and refusal edge. Expansion
reports the complete live stack for this rejection (at most eight duties),
in innermost-first order. Generated bindings and temporary duties are not
silently discarded: they make this diagnosis unsupported.

After [building the imports](#replay-a-pilot), run the example from `core/`.

```sh
case_dir=../surface/tests/context/owner-origin
lake env lean --run -- tools/OwnerRefusal.lean \
  "$case_dir/refusal-evidence.vive" "$case_dir/provider.vive"
```

The returned JSON has `status` set to `explained`. Run the same command again with `--expand` followed by the value of its `receipt` field. The expanded report names the held `inner` and selected `outer` bindings. The [pilot script](check_refusal_evidence.py) also edits the caller and provider to check when a receipt becomes stale.

Expansion rechecks instead of trusting the receipt. The address binds
captured Source and provider closures, their selections, the normal
profile, Lean version, schema, and the rederived diagnostic and evidence.
It is not an attestation of the checker binary or an API-cache hit.
The ordinary diagnostic, admission, and cleanup are unchanged.

`check_refusal_evidence.py` exited 0 at base `d8cdd2042` plus this pilot.
The authored control caught the first wrong actual and checked the two
live duties and their exact `settle` formal. `Err(0)` remained ordinary
refusal. The same ownership conflict in the success arm did not get a
refusal explanation. Changing Source or private provider text invalidated
expansion; reversing the two transfers admitted the fixture. The check
did not test agent repair cost or returned-owner lineage. Keep the report
opt-in; do not add repair syntax on this evidence.

## Observe publication around a grouped scatter refusal

The oracle runs the existing checked `scatter` root through the Reference
machine and compiles both normal and `--without loop-lowering` C exports.
It checks untouched binaries for ordinary return, final bytes, padding,
and host canaries. A second copy records the fixture's destination stores
and group authorization decisions. Store order is compared exactly on
scalar paths and within each row; only rows of a fully authorized,
disjoint group may be reordered in the comparison.

For the [replay](#replay-a-pilot), select `check_commit_prefix.py`.

`check_commit_prefix.py` exited 0 at base `d8cdd2042` plus this pilot:
five Reference controls, 20 untouched native endpoint checks and 20
emitted-C trace checks with Lean 4.19.0 and Clang 18.1.8. The seven-byte
loan refused without publishing. The eight-byte refusal kept the preceding
big-endian store. With eight-row groups active at `-O2`, refusal in row 18
(zero-based) discarded staging for the group starting at row 16; scalar
replay completed rows 16 and 17 and preserved only the first field of row
18. `-O0` uses the emitter's scalar fallback even with the pass enabled.
At `-O2`, injecting an early publish/restore at byte 132 preserved the
endpoint but failed the same store oracle; the injected grouped path was
inactive at `-O0`.

The C recorder covers the enumerated sites of this fixture. It is not a
trace of the untouched machine code or a general host observation model.
The pilot does not cover live-owner refusal or alternate providers, prove
native refinement, measure speed, or change optimizer selection. Keep
the check as a regression for the existing optimization boundary.

## Revalidate a closed decision receipt

`core/tools/DecisionReceipt.lean CALLER` accepts newline-delimited JSON with
`mode` (`cold`, `full`, or `footprint`), `profile` (`normal` or `limited`),
`input` (an unsigned word), and a caller-supplied `revision` label. The pilot
keeps one ordinary Reference `ok`/`err` result in memory. It admits the
fixture-shaped, raw Core `run` -> `choose` graph again on every request and
rechecks the captured files. It compares the entire key, not its displayed
fingerprint: exact loaded bytes, canonical file paths and import edges,
selected declaration, local absence or presence, imported alternative,
checked argument and exit slots, input, fuel profile, and schema. `full`
also requires the same revision label; `cold` never reuses. `producer`
names the revision that computed the result and `observed` the revision on
this request. The label is not an authenticated Git identity.

On canonical base `9f9c8a7f4` plus the pilot, `check_decision_receipt.py`
exited 0: 12 warm/cold comparisons against hand-written expected decisions,
and two unsupported queries. An unloaded edit permitted footprint reuse but
required a full-mode recomputation. Profile and input changes invalidated
independently. Changing the body alone changed refusal to output `15`
without changing the selected declaration or slot contract. Retargeting a
symlink to byte-identical content invalidated by identity. A new private
local `choose` displaced the still-visible import and returned `105`.

This skips evaluation, not loading or admission. It is same-process and
fixture-bounded, not a compiler cache, proof receipt, signed attestation or
concurrent snapshot protocol. Faults are not cached. No speed gain was tested.

## Qualify explicit wide arithmetic at the boundary

The unsigned control calls the existing Core `word_product` library and
compares a checked narrow result with a full product followed by an explicit
fit check. A separate entry reads and publishes eight-byte little-endian
values through a borrowed boundary. Hand-written expectations include
`0 * MAX`, `MAX * MAX`, a 32-bit carry, a multibyte fit, short destination
refusal, overflow, overlapping host views and untouched canaries. The C
control also forces and checks the portable limb path with Clang
`-U__SIZEOF_INT128__`; this is not a cross-platform claim.

The signed Surface control compares checked `(x + 3) - 3` in `Small` with
named `Wider` conversions. At `x = 1`, narrow `x + 3` traps while the
explicitly widened intermediate is `4` and the final narrowing returns `1`.
`(x - 1) + 1` traps at the signed minimum but succeeds at the adjacent input.
The Surface CLI observes a trap; the scalar export's failure exit publishes
no result word. The test passes the signed extremes using the canonical
decimal-string wire form.

At the same base plus this pilot, `check_wide_arithmetic.py` exited 0 on
x86-64 Linux with Clang 18.1.8: 26 unsigned Reference decisions, 64 unsigned
native decisions (five overlap refusals), 14 Surface decisions, 14 lowered
signed Reference decisions and 28 signed native decisions. Unsigned linked
ELFs were 14,688-15,112 bytes; one compile/link sample per treatment was
62-81 ms. These are individual shared-library controls, not complete
deployments or a performance comparison. Keep explicit conversions and
the trap/refusal controls; no implicit widening or new arithmetic syntax.

For the [replay](#replay-a-pilot), select `check_decision_receipt.py` or `check_wide_arithmetic.py`.

The local replay rebuilt 514 Lean modules from matching sources and reused
59 source-matched imports. The counts above describe the focused controls,
not a full conformance run or a native refinement theorem.

## Refresh a missing Surface lookup after retargeting

`core/tools/LookupRefresh.lean ENTRY cold|warm` reads `query` lines and
observes one authored `p.pick()` call in a complete acyclic Surface module
graph. It compares the exact current alias target, physical paths, call
site, local candidate, and target member's visibility and position before
reusing one answer in process. It still loads and parses the graph, collects
names, admits and lowers the current program, and runs Core Reference.
Neither the cached name nor a prior body can authorize execution. Missing
files and cyclic imports return the current diagnosis without a lookup
receipt. Disk rechecks do not make the query an atomic workspace snapshot.

`check_lookup_refresh.py` exited 0: 23 warm/cold comparisons against
independent expected origins, diagnostics and results. After retargeting
`p` from A to B, the member remained absent but the dependency became B.
Adding it to A did not invalidate the current answer; adding it to B did.
When both providers resolved, A and B returned `90` and `17` respectively.
A same-position private declaration did not resolve; an unchanged public
selection returned `29` after the body edit from `17`. Moving the declaration
alone refreshed its source position. Missing-file and cycle refusals did
not mask the later repaired graph. A separate resolver-only collision used
a real mixed frontend projection: adding and removing the caller-local
projection invalidated the receipt, and only its unchanged repeat reused
it. The collision is not an admitted mixed program.

Eight alternating fresh-process pairs, 32 identical queries per process,
measured median total child CPU of 2.053 s warm and 2.134 s cold; median
peak RSS was 855,668 and 853,900 KiB, respectively. This includes Lean
startup, complete graph reload, and current execution in both treatments.
The small difference is not evidence for a production cache or speedup.

## Validate the selected Core motion plan

`ValidateMotion.lean` audits the actual speed choices for `chase` and
`peeled` in the pointer-root export of `observe_motion`. It derives cyclic
membership and latch coverage independently from checked CFG edges,
requires every replacement site to be visited, and compares original word
expressions and cached words on every supported one-lap path. It checks
availability and totality separately; no scratch update can publish a word
at a different checked site. An OR substitution keeps its placement
eligibility but fails the value check. Omitting or doubling the private
update on any of the three backedges fails the recurrence check. A guarded
divide is allowed at its original PC; moving it onto the bypass is rejected
by the placement check. In the actual separate `div_guarded`/`div_early`
controls the quotient is `4` in both, but moving the division introduces
ordinary refusal for a zero divisor instead of returning `19`.

`check_motion_placement.py` exited 0: 13 Reference motion histories, 52
untouched native histories, and 13 native histories on a separate emitted-C
copy instrumented for initialization and advances in each worker. The
division control adds four Reference and eight native decisions. The speed
body is present only with loop lowering enabled at Clang `-O2`; with it
disabled, and at `-O0`, the original body remains. The zero-trip and
peeled first-lap cases distinguish before-guard from first-backedge
initialization. Both `chase` latches are exercised. Multi-lap histories
observe three advances for `chase` and two after `peeled`'s first lap;
refused histories retain the already-completed output prefix and canaries.

The work covers two selected single-loop profiles, not effects, arbitrary
control flow, general termination or the C compiler. The modeled checks
are not a Lean refinement theorem; the trace is not a trace of untouched
machine code. No new optimization or compiler fallback was installed.

### Distinguish anticipation from permission

On compiler source `85384239a3`, the fixture follows ordinary checked
successors from a proposed placement to the original divide. A shared,
completed suffix of a diamond is safe to visit twice; an active ancestor
witnesses a path that can avoid the divide. A call is a separate obstacle
even when both its continuations go directly to the divide. A write to
either divide operand changes the reaching definition. An unsupported
instruction or exhausted traversal budget gives no positive evidence.

The focused runner above exited 0 on x86-64 Linux with Lean 4.19.0 and
Clang 18.1.8. Its eight independent class/permission expectations passed:
exit bypass, avoiding cycle, unknown call completion, changed operand,
all-path diamond, exhausted diamond, original site and total XOR. Only
the last two passed the placement check. The guarded and peeled workers
each retained three replacement sites, with two and one backedges
respectively. The replay also passed 13 Reference, 52 untouched native
and 13 instrumented histories, plus four Reference and eight native
division decisions. No operation was moved by this experiment.

For the [replay](#replay-a-pilot), select `check_lookup_refresh.py` or `check_motion_placement.py`.

The final checks ran on base `bc0b2c186` plus these pilots, pinned Lean
4.19.0 and Clang 18.1.8 on x86-64 Linux. The source-matched replay exited 0
with 510 rebuilt modules and 58 unchanged historical imports. Independent
Claude and Codex source reviews led to stronger visibility, shadow,
coverage, symbol interpretation and checked-bypass controls. Earlier
Codex attempts timed out; the focused Codex review returned findings.
[The joint plan](../../surface-core-plan.md#research-follow-ups-after-the-bounded-pilots)
keeps the signed-predicate lowering and typed-draft experiments separate.

## Qualify a signed predicate against its checked export

[The Surface fixture](../../../surface/tests/numeric/signed/predicate.vive)
uses `a > b` as a Boolean value and as a branch with distinct result words,
17 and 29. The validator loads the actual `emit-core-export` product with
Core's checker. It follows the resolved slot operands, both comparison
successors and the explicit shared call's ordered actuals. It refuses
unmodeled reachable instructions rather than treating them as no-ops.

[The Lean proof](../../../core/tests/integration/integers/SignedPredicate.lean)
shows that XOR with the sign bit shifts the mathematical signed key by
`2^63`. For an accepted projection, Core's actual `Bin.eval` and `Cmp.eval`
therefore induce the same selected result for all pairs of 64-bit words.
The theorem is about that projected expression; neither projection from
the checked graph nor Reference, optimization, C rendering, Clang, host
transport, effects or ownership is proved here.

The harness uses Python signed comparisons as its independent expected values.
The Surface driver itself lowers `run` to Core Reference; it is not a second
evaluator. The explicit export is checked for the expected value/branch and
inline/shared shape, then replayed through Reference and both Clang `-O0` and
`-O2`. Negative controls mutate real exports and require Core admission,
projection rejection and the deliberately wrong Reference result.

`check_signed_predicate.py` exited 0 on `74aa0006e` plus this pilot, using
Lean 4.19.0 and Clang 18.1.8 on x86-64 Linux. The source-matched replay
exited 0 with 510 rebuilt modules and 58 source-identical historical imports.
The matrix uses 59 input pairs per shape: all 49 from `[-3,3]` and ten
boundary pairs around signed minimum, maximum, equality and opposite signs.
It passed 118 Surface-driver, 236 explicit Core Reference and 472 native
observations across four checked shapes. Lean reported `propext`,
`Classical.choice` and `Quot.sound`; no custom axiom or `sorryAx`.

Six mutants were admitted by Core, produced the deliberately wrong
Reference result and failed the projection: missing bias (`0,-1`), swapped
select operands, swapped select result arms, swapped branch destinations at
equality, and swapped shared call arguments for both forms.
Claude and Codex source review led to controls on shared result provenance and
exact boolean/word observations. The broader Codex attempt timed out; the
focused review returned concrete findings. No syntax, ABI, optimizer
selection or paired-specification change follows.

For the [replay](#replay-a-pilot), select `check_signed_predicate.py`. This script also exercises the later proof controls below.

### Connect checked predicate sites to Reference steps

The subsequent [site witness](../../../core/tests/integration/integers/SignedPredicate.lean)
is taken from the actual instruction lookup in each exported entry or its
shared callee. For any input words, if the old slots resolve the two biased
operands, the theorem about `Reference.Machine.advance` gives the selected
branch edge with the same slots or the success edge with exactly the
selected word written. It preserves memory and the continuation stack.
Only the chosen select arm must be readable, and it is read before writing
the destination, including when they alias. The certificate still does not
prove how the entire graph establishes these premises, restores a shared
call's slots, or reaches the return, and it does not prove native behavior.

The same command exited 0 for this extension on Lean 4.19.0 and Clang
18.1.8: 118 Surface-driver, 236 explicit Core Reference and 472 native
observations across all four shapes. Six admitted mutants still failed
projection. Both printed theorem reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. Preliminary runs failed on a
multiline axiom-report parser and a Lean witness binding; both were
corrected before the complete replay.

### Prove complete inline signed Reference frames

The checked inline `compare_value`, `compare_branch`, and `compare_join`
exports now build a [proof-carrying path](../../../core/tests/integration/integers/SignedPredicate.lean)
from `Reference.Machine.frame` through the exact checked instructions to
`Reference.Machine.exec` termination. For every pair of input words and
arbitrary initial memory, the chosen path agrees on every physical exit
slot, the designated output read, and unchanged memory. The branch
premises select the executed successor. The additional join fixture
requires a common non-return `set` reading a register with different
symbolic values on the two paths. Separate correct returns qualify as a
branch but not as that join.

The command above exited 0 on Lean 4.19.0 and Clang 18.1.8: 177 Surface
observations, 295 Core Reference observations, and 590 native observations
at `-O0` and `-O2`. There were five checked export shapes and three full
inline frames. Eight mutants passed normal Core admission and were
rejected by the certificate; each produced the independently expected
wrong word. The two separate-return observations are additional. All
three Lean reports list only `propext`, `Classical.choice`, and `Quot.sound`.
One initial run failed elaboration; the next elaborated successfully but
timed out re-elaborating at each export. The successful harness compiles
and audits the unchanged module once, then runs the imported entry point.

This is an acyclic bounded signed-predicate projector, not a general Core
validator. The two shared exports retain the earlier local site theorem;
shared restore, failure paths, effects, and the native backend are not
proved by the inline receipt.

### Prove the generated shared signed Reference frame

For generated `compare_value`, the [fixture certificate](../../../core/tests/integration/integers/SignedPredicate.lean)
instantiates [`whole_argument_call_exec`](../../../core/Vive/Core/Reference/WorkerExecution.lean)
on the admitted wrapper. Core admission inserts two private value copies
before the two explicitly emitted copies. The checked call passes slots
`[3,4,2]` in that order, including vacant slot 2. The checked callee's
straight successful exit supplies both retained formals and the signed
result. The caller restores these arguments and returns directly, without
a separate write. For every pair of input words, execution policy, and
initial memory, bounded Reference execution returns exactly
`[a,b,result,a,b,a,b]` and leaves memory unchanged.

The same command exited 0 with Lean 4.19.0 and Clang 18.1.8 against
compiler sources at `49738cf8d4`: 177 Surface, 295 Core Reference, and
590 native observations (`-O0` and `-O2`); five certified shapes, three
complete inline frames, and one complete shared frame. Ten admitted
wrong-result mutants, including swapped actuals, a stale caller write,
and a wrong worker output, were rejected. Three additional Reference rows
read all seven physical slots. Two admitted worker variants switch one
`val` formal to a mutable word slot and overwrite it after computing the
correct Boolean. Reference restores the changed value into exactly that
caller's passed copy; both variants fail the corresponding retained
formal check. Two separate-return join controls remain. All four axiom
reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

Earlier proof attempts timed out elaborating repeated bounded machine
unfolding. One-step lemmas avoid that expansion. The first elaborating
version still refused the generated wrapper: it counted two locals from
the emitted spelling and missed the additional checked value copies.
The proof uses the actual admitted instructions and all seven slots.
This receipt does not cover a complete shared branch, failing or
consuming calls, effects, or correctness of native code generation.

**Shared branch extension.** On compiler base `5fd3d4ef15`, the same
receiver exited 0 for five generated shapes: three complete inline and two
complete shared frames. Each reachable return now supplies evidence for
both retained inputs and its actual result slot. The branch combines that
evidence using the same unsigned comparison as the checked Reference step.
For `compare_branch`, the wrapper restores `[a,b,r,a,b,a,b]` and the original
memory, with `r = 17` if signed `a > b` and `29` otherwise.

The run matched 177 Surface, 295 Core Reference and 590 native observations,
including signed extrema and equality. Six positive whole-slot observations
and four retained-input mutants exercised the shared cases. Two mutants
corrupted different inputs on opposite branch exits; the public result was
right on both paths. The affected slot was wrong only on the activated path.
All ten earlier wrong-result mutants and both join controls still passed
their expectations. All four axiom reports contained only `propext`,
`Classical.choice` and `Quot.sound`. Native observations are not a native proof.

## Preview a scalar Surface return without executable holes

The [read-only preview](https://github.com/vive-code-lang/vive/blob/5ed5d960cffbfb28a78bd237bebeffb1178abc53/surface/tools/typed_draft.py) binds one
checked authored `return` to the same source or source-plus-provider revision
used by the writer. It returns a nominal obligation and an exact Unicode
payload range, including identifiers longer than one character. It never
reads an incomplete expression as executable. The ordinary writer has
sole publication authority and rechecks the combined revision and candidate.

The [independent packet and matched trial](../../../surface/tests/editing/typed-draft/README.md)
exited 0 on `dfe720bb6` plus the frozen packet and preview candidate.
The source replay used Lean 4.19.0: 503 rebuilt modules with 58 reused
source-identical imports for Surface/Core loader; one additional rebuilt
provider-declaration module. The scratch adapter ran the real Surface
server and provider declaration worker. Two direct CLI controls returned
the exact multi-character and Unicode ranges (exit 0), rejected the
adjacent coordinates (exit 2), and left input bytes unchanged.

The grader checked six preview rows, eight accepted repairs with 223
runtime observations, seven refusals, and fresh/stale provider controls
on an unchanged public interface. Two preliminary checks failed before
model calls: a row-container mismatch in the harness and a preview
extent that used the first character of the last token. The model
comparison completed all three pairs: one accepted typed repair and no
accepted text repairs. The only success preserved the intermediate trap.
Both arms missed nominal syntax and branch-placement/byte preservation.
Do not promote this opt-in observation to a syntax, performance, pricing,
or whole-agent claim.

### Splice a fixed payload without reprinting its context

The [mechanical follow-up](../../../surface/tests/editing/typed-draft/README.md#compose-a-payload-without-reproducing-the-function-body)
provides a candidate-only `--payload` mode, requiring the same preview
revision. It preserves the authored semicolon and all bytes outside the
range. It does not grant new edit authority: the original checked writer
must accept the body with the same revision.

`check_splice.py` exited 0: four fixed payloads passed 201 Reference
observations, a type-invalid candidate refused at the writer, and the
provider-bound handoff refused after the provider changed.
The real CLI composed the branch payload (exit 0) and refused a missing
revision (exit 2) without writing. The original preview controls replayed
with exit 0; the model comparison was not repeated.

### Compare fresh payload-only repairs

The [four paired tasks](../../../surface/tests/editing/typed-draft/README.md#fresh-payload-only-comparison)
held source, revision-bound splice, ordinary writer, nominal conversion
example, answer shape, and oracle fixed. Only one arm received the checked
range and obligation. `check_payloads.py --claude` exited 0 with eight
accepted and eight rejected controls, 84 control observations and seven
observations for the shared example. The four model pairs completed:
2/4 first-attempt and 3/4 final in each arm, with no discordant success.
The six accepted model answers passed 64 Reference observations in total.
Both arms invented checked-add APIs on the same early-branch task,
while the fixed ordinary `n+2` candidate passed its independent oracle.
Do not pool this experiment with the older whole-body comparison. It
gives no evidence for selecting typed preview by default.

The compiler sources were those at `3bc48fab2`. The cohort ran over the
packet checkpoint `206216fdd3` plus the final example and harness; the
executed packet SHA-256 was
`6b96d8d3fa82c1554ab3c461fb529b4eb77b055d394916b5c34a081d98ea2afe`.
The pinned Lean 4.19.0 source replay reused 58 unchanged imports and
built 510 from current source. The memory guard stopped the first replay
exit 1; the resumed replay reused its 341 completed imports and exited 0
after building the remaining 169. An adapter launched the original Surface
server; it did not simulate its checker or Reference behavior.

The [private release asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-payload-only-20261127.tar.gz)
contains the original synthetic prompt and response rows. Restore it with
`python3 scripts/artifacts.py restore surface-payload-repair-cohorts --from release`.
The transcript SHA-256 is
`46aad30b7b40b4991b032d8b0d05448d8d9d07a229bccac5366e8fbd340aafd2`.

### Compare an executed checked-arithmetic example

The [new matched packet](../../../surface/tests/editing/typed-draft/README.md#checked-arithmetic-example-comparison)
compared the same revision-bound repair flow with and without an executed
operator example. The ordinary writer, nominal conversion example,
private behavior oracle and diagnostic policy were identical. The retained
prompts confirm the operator example was the only first-attempt treatment
difference, with two task pairs starting in each arm.

`check_payloads.py --arithmetic --claude` and the receipt check exited 0
at packet revision `6d85787f1e`. The current compiler runner was Lean
4.19.0 replaying `69529680a0` compiler sources: 503 rebuilt imports and
58 source-identical historical imports. The first replay stopped at the
memory guard (exit 1); the resumed replay reused the 212 completed
imports, rebuilt the remaining 291, and exited 0. The legacy no-model
controls also passed. All four new pairs completed: diagnostics 2/4 first
and final; arithmetic 3/4 first and 4/4 final. The diagnostic arm invented
operators or methods on both misses. The arithmetic arm used fewer known
tokens but had higher provider-estimated cost. This is four near-transfer
tasks on one model, not a causal population estimate, a wrapping-model
result, or grounds for a grammar change.

The [private release asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-arithmetic-example-20261128.tar.gz)
restores through `surface-payload-repair-cohorts`. Packet SHA-256:
`fd069093051775f5388a472dcf55817d3ac175ad9889549736a166ba5d66a2c1`;
transcript SHA-256:
`f7fa129f318157e16c97f0155640cfcccea5648f283f4629c6792003e8474a7f`.

### Compare equal-length executed examples on new tasks

The [frozen registration](https://github.com/vive-code-lang/vive/blob/5ed5d960cffbfb28a78bd237bebeffb1178abc53/surface/tests/editing/typed-draft/README.md#length-matched-scalar-comparison-registration-not-a-model-result)
compared the same arithmetic example with an executed, equally long neutral
example. Each arm received the same conversion example, writer, hidden
full-domain oracle, feedback rule, and at most one repair. Four tasks tested
near transfer; four had different problem shapes. The control matches
bytes, not provider tokenization. Compiler qualification exited 0: 16 valid
controls accepted, 16 mutations rejected, 90 task and 23 example observations.

On `claude-sonnet-4-6`, low effort, both arms accepted the **same five of
eight tasks**, on the first attempt and after repair. Both passed all four
near tasks and the interval-membership task. Neither repaired clamping,
magnitude or conditional reflection. No discordant pairs; no replication
of the earlier advantage on this comparator. Neither a population-level
equivalence claim nor evidence for a new operator or default prompt.

| Arm | Requests | Input / cache creation / cache read / output tokens | Request time (s) | Reported USD |
| --- | ---: | ---: | ---: | ---: |
| Neutral | 11 | 22 / 11833 / 0 / 155 | 29.164 | 0.073389 |
| Arithmetic | 11 | 22 / 11903 / 0 / 164 | 28.794 | 0.073944 |

All 22 responses had a grade and meter; runner exit 0. Reported USD is
not a billing statement. See the [per-attempt results](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/scalar-guidance-results-20261212.tar.gz)
(`scalar-guidance-results` restore group) and the separate
[qualification receipt](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/scalar-guidance-qualification-20261212.tar.gz)
(`scalar-guidance-qualification`). No further arms or reruns of this frozen
cohort; keep examples optional.

## Localize independent Surface return failures

The [closed-return observer](../../../surface/tests/editing/diagnostic-islands/README.md)
reports an authored return obligation and preserves actual native
diagnostics from independent declarations in a single captured module.
It runs the unmodified whole-module check separately, then checks each
closed return in a whitespace-preserving overlay. It refuses declarations
that may depend on masked siblings. A blocked ancestor is a structural
dependency of the rejected expression, not an inferred type or another
reported error.

`check.py` exited 0: both nominal and missing-name failures were located
on their original Unicode coordinates (same-line declarations, tabs and
CRLF); four independent repair/stability variants behaved as expected.
Five out-of-profile inputs, a parser duplicate, and a controlled stale
capture refused. Two opposing on-disk/overlay rows established that the
checker used the supplied snapshot. The actual CLI exited 0 for a report
and 2 for a stale token, with source unchanged. An initial run exited 1
because the fixture expected the research refusal instead of the earlier
ordinary parser's `S_DUPLICATE`; the parser's diagnostic is retained.
No provider graph, dependent function, executable hole, or program rewrite
is admitted by this experiment.

### Distinguish one blocked local caller

The [opt-in local-call profile](../../../surface/tests/editing/diagnostic-islands/README.md#one-local-scalar-call)
admits one authored edge to a local scalar leaf. A failed leaf owns its
one ordinary diagnostic; the caller is marked `not-run`, not successful.
When the leaf passes, checking keeps both exact declarations in the
overlay. The matched run exited 0: five dependency variants, latent caller
name and nominal errors revealed only after repair, three Reference
observations, seven shape refusals, and CLI exit 0. A same-length on-disk
edit after the leaf returned still used the original captured caller
overlay and refused the stale report. The default independent profile and
its Unicode, overlay, parser and stale controls still pass. No provider
graph, multi-hop dependency, repair, or compiler change was introduced.

### Reuse a parsed module without reusing diagnostics

The [matched comparison](../../../surface/tests/editing/diagnostic-islands/README.md#reuse-one-parsed-module)
at `70c9b228d8` uses 24 scalar functions, two nominal domains and one local
call. Each timed observation had to equal the entire report from the
ordinary masking observer. A separate oracle checks the locations, errors
and caller status. Same-length edits invalidate the observation; repairing
the leaf exposes the caller's own error. Neither arm supplies a value for
a failed expression or drops an eligible check.

On x86-64 WSL2 (Core Ultra 9 185H, Python 3.12.7), both arms used one
warmed Lean 4.19.0 interpreter and compiler source `85384239a3`.
`compare.py --extra-functions 20 --rounds 3` exited 0: 12 pairs after a
warm-up pair per input. The original `check.py` also exited 0, including
its three Reference executions. Observed and stale `--snapshot` CLI
invocations exited 0 and 2. Medians below are for whole observations,
excluding process startup; counts are per observation.

| Input | Parses: mask / snapshot | Checks in each arm | Mask wall ms | Snapshot wall ms |
| --- | ---: | ---: | ---: | ---: |
| Blocked caller | 26 / 1 | 24 | 74.32 | 36.54 |
| Changed failed leaf | 26 / 1 | 24 | 73.72 | 36.56 |
| Failed caller after leaf repair | 27 / 1 | 25 | 78.83 | 38.39 |
| Healthy | 27 / 1 | 25 | 83.95 | 43.43 |

This measures a single generated module shape and an interpreted adapter,
not compiled editor latency. The remaining admissions still consume time.
The subsequent [compiled edit and repair](../../../benchmarks/results/2026-12-11-surface-compiled-edit/README.md)
included startup and did not meet the adoption threshold. Keep the feature
opt-in. To inspect the [raw interpreted samples](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-snapshot-20261211.tar.gz)
from the repository root:

```sh
python3 scripts/artifacts.py restore surface-diagnostic-snapshot --from release
jq '.samples[] | {case, pair, arm, parses, checks, parseNs, checkNs, wallNs}' surface/tests/editing/diagnostic-islands/snapshot-20261211.json
```
