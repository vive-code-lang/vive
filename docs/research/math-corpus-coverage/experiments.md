# Read-only Core and Surface pilots

Scope: the first two [research proposals](proposals.md). Both inspect a current checked program. Neither changes admission, optimization selection, source grammar, ABI, or execution. In particular, a report is not a new proof or a permission to erase a guard.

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
