# Bounded Core and Surface pilots

The first two [research proposals](proposals.md) inspect current checked programs.
The later pilots test diagnosis expansion, native publication order, reuse of
one checked decision, and explicit numeric boundaries. None changes grammar,
admission, optimization selection, or ABI. A report is not proof or permission
to erase a guard.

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

From `core/`, with the repository's pinned toolchain:

```sh
lake build +FrontendMain +SurfaceMain +Vive.Surface.Authoring.OwnerOrigin
lake env lean --run -- FrontendMain.lean opt inspect \
  tests/integration/checked_optimizer/frontier.vive crossed \
  --through frontier --at bytes.read --json
lake env lean --run -- tools/OwnerOrigin.lean \
  ../surface/tests/context/owner-origin/source.vive \
  ../surface/tests/context/owner-origin/provider.vive run 18:28 20:21
lake env python3 -B ../docs/research/math-corpus-coverage/check_experiments.py lean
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

From `core/` with the pinned Lean and the imports built:

```sh
lake env lean --run -- tools/OwnerRefusal.lean SOURCE PROVIDER
lake env lean --run -- tools/OwnerRefusal.lean SOURCE PROVIDER --expand RECEIPT
lake env python3 ../docs/research/math-corpus-coverage/check_refusal_evidence.py \
  "$(lake env which lean)"
```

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

```sh
# From core/ with the pinned Lean, built imports, and Clang on PATH.
lake env python3 ../docs/research/math-corpus-coverage/check_commit_prefix.py \
  "$(lake env which lean)"
```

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

Run both focused checks from `core/` with the pinned Lean 4.19.0 imports
built and Clang on `PATH`:

```sh
lake env python3 -B ../docs/research/math-corpus-coverage/check_decision_receipt.py "$(lake env which lean)"
lake env python3 -B ../docs/research/math-corpus-coverage/check_wide_arithmetic.py "$(lake env which lean)"
```

The local replay rebuilt 514 Lean modules from matching sources and reused
59 source-matched imports. The counts above describe the focused controls,
not a full conformance run or a native refinement theorem.
