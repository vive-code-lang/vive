# Bounded nested admission qualification

This record describes pre-1.0 experiments. See the [typed settlement client and replay](../../../README.md) for current instructions.

The normal CLI is qualified at matching source and tools `345647e9`, with paired
rule [S-OWNER-010](../../../../../../spec/SPEC.md#s-owner-010) in D58/C57.
The incoming D57 immutable-byte descriptor rules and reviewed `64c40a5e`
source inventory remain intact. No Core implementation change was needed.

## Actual public qualification

Raw [receipts](../../../../../../../docs/spec/results/nested-public/tools.json)
retain seven normal `check`/API/context/emission/Core cases, all three context
formats, nine closed tool routes, and the original five positive, 26 source and
18 module refusal cases. The source run retains 66 command receipts plus the
85 embedded legacy receipts. Same-path provider edits add 62 receipts, eight
refusals and ten checked contracts across both query engines.

| Independent receiver | Reference / native observations | Policy-control observations |
| --- | --- | --- |
| Inferred, explicit, generation, ambient success/refusal | 32 / 192 | 72 / 72 |
| Forced ordinary exits | 30 / 180 | 14 / 14 |
| Literal/exchange with both helper outcomes | 12 / 96 | 36 / 36 |
| Named ordering and both branch results | 5 / 15 | 2 / 6 |
| **Total** | **79 / 483** | **124 / 128** |

These are finite observations across selected fixtures and build profiles, not
counts of distinct language guarantees. Native profiles retain Clang O0/O2 and
fatal ASan/UBSan; allocation denial and untouched refusal outputs remain in their
applicable receivers. Deliberately wrong policies still fail the independent
expectations. No physical adapter, arbitrary owning sum, public owning export,
complete application parity or aggregate token win follows.

`public_evidence.py` and the existing independent native validators recheck every
retained route; corrupted custody/context, false admission and substituted
internal receipts fail. The full 583-test suite passes. The readers pass 16 Chromium theme/viewport cases
plus keyboard, offline and motion flows. Old internal records retain their own
source revisions and qualification boundaries.

## Surface rule

Within one standalone private operation, a written continuation may terminate
with another checked operation call. The initial `core.NAME` selects the sole
provider. Nested `NAME` and `core.NAME` resolve only in that provider's public
callable declarations. There is no import search, overload selection, dynamic
dispatch or inference from an operation's name. A call matching the private
entry name needs explicit qualification. `drop` and `exchange` retain their
intrinsic grammar; same-named provider calls require `core.`.

```vive
module settlement;
finish = core.late_ack() {
  recycle() {
    close_ready() both { return (reused:1); }
  } else { return (reused:0); }
}
```

Each nested call supplies success and refusal bodies. `both { ... }` explicitly
chooses one authored policy for both outcomes and requires identical **complete**
post-call live frames. Equal frames do not prove equal behavior. A nested return
retains the enclosing initial outcome; it does not silently convert an inner
refusal into the outer operation's refusal. A terminal call cannot be followed
by another statement in that sequence.

Every actual must satisfy the checked formal's closed type, exact root anchor,
entry occupancy and both exit obligations. An omitted incoming resource role
requires exactly one matching live role; names cannot break an ambiguity. Word
inputs require explicit role bindings. Omitted outputs use their formal names
only when those names are compatible and vacant. New or changed provider duties
must be retained or repaired explicitly. The exact root stays live throughout.

`return (role, ...)` keeps S-OWNER-009 membership semantics. Its permutation
cannot reorder private outputs. A named word binding such as `reused:1` introduces
a semantic result field. Collect all success-field labels before provider
elaboration and order them by ASCII spelling. Every leaf of the initial success
outcome must bind exactly that set once, from bounded literals or live raw words.
Fields cannot shadow provider slots or live roles. Initial refusal cannot bind
success fields. A bare word return cannot substitute for a named field when a
result row exists. Opaque duties remain explicit membership entries.

Result labels are interface fields, not alpha-renamable locals. A rename that
crosses the canonical order changes the derived private contract; field binding
permutations do not. This produces existing flat Core roles, not a stored tuple
or new runtime object. A future Surface caller must match semantic fields using
the checked contract rather than assuming an old positional layout.

Preserve existing initial retained-word literal specialization, explicit buffer
exchange/refusal, disposal and full-width observed words. Hidden operands are
initialized before the initial call and disposed on both of its ordinary exits.
They remain unavailable to authored bodies and count toward the complete frame
budget. Local word slots have fixed types and may not capture initial-provider
or result slots; occupied slots cannot be redeclared. The existing per-body
duplicate-local rule remains. No numeric conversion, implicit finalizer, wait,
cancellation, event authentication or trap-based cleanup is introduced.

Both authored and expanded work are bounded: 256 authored actions, 256 expanded
actions including generated returns/transfers, 256 complete frame slots including
hidden operands, and nested-call depth 32. The call limit is depth, not a total
call count; the expanded-action budget independently bounds total work. Shared `both` syntax does not expand during
parsing; checking still enforces the expanded-work bound. Existing source, token
and module budgets remain. These are compiler limits, not termination proofs.

## Grammar and tool boundaries

Update `operation-body` to contain zero or more existing actions followed by one
terminal return or nested call. Named result entries extend the return list;
nested actual bindings are `formal:role`, distinct from the initial bounded
literal bindings. `both` is contextual only immediately after a nested argument
list. It remains an ordinary identifier elsewhere. No explicit result header,
positional-return alternative, multiple provider, stored closure or public owning
export is added.

The private-unit profile is `private-nested-operation-continuation`.
Existing flat programs retain `private-operation-continuation`, their contract
order and all frozen diagnostics. Complete context includes authored source,
semantic result fields, actual ordered roles/types/anchors, initial bound
literals, both ordinary exits and identity-forwarded exits. It must not call a
body a static alias, certify Core admission before it happens, or bind an external
provider to a source-only revision. Source maps cover generated declarations,
hidden-operand handling, calls, actions, returns and the closing procedure.
`result_fields` lists semantic word labels in contract order, including an empty
list when the nested unit has only ordinary role membership. Ordinary exposed
locals remain in `roles`; they do not acquire semantic field status from being
words. The internal positional control's generated names are not semantic fields.

Public API selection, ordinary standalone execution, native owning export,
imported operation units and scalar body-editing remain closed. Only private
`emit-core-unit` is extended. Explicit Surface imports named `core` retain their
meaning and cannot activate this profile. The module must still contain exactly
one private declaration without imports or local types.

## Core companion and compatibility review

The companion should describe Surface emitting nested ordinary Core calls with
complete live roles on both exits. Core's checker, instruction set, ownership,
visibility, descriptor identity and host admission remain unchanged. The same
exact word-slice anchor is retained; no broader immutable-bytes, scoped-wrapper,
multi-view, concurrency or physical I/O connector follows. Preserve the incoming
descriptor-witness edition and its reviewed source inventory.

Review VC-004/005/011/012/013 mappings and profile descriptions in the manifest.
Preserve existing SF/RP guarantees, all resource cases including SSH, and both
layers' implementation/proof limits. Keep historical records pinned to their
actual sources. Internal module receipts at `88b9bc2a` and `1929b02b` establish
finite evidence only; they cannot be relabeled as public CLI qualification.

## Requalification gates

1. Freeze the actual public source/context/tool corpus before enabling defaults.
   Preserve the old five positives, 26 source refusals and 18 module refusals.
2. Run normal `check`, `api`, context in all three formats and `emit-core-unit`,
   followed by real Core admission. Exercise new named/nested sources, privacy,
   unchanged flat behavior, same-path provider edits and source freshness.
3. Repeat the independent native lifecycle, generation, both branch results,
   literal/exchange and forced-refusal receivers through normal public emission.
   Keep allocation denial, wrong-value/policy controls and refusal sentinels.
4. Update both references and mappings after coordinated handback. Rebuild HTML;
   run static, affected conformance and required reader/link checks. No Core
   source-lock refresh is implied by this Surface-only change.
5. Publish focused commits and notify the board. Continue larger independently
   specified clients and full source/context accounting. Local source ratios
   above 2x do not settle the aggregate or whole-agent gate.

## Receiver commands

Every receiver needs `--lake PATH`, `--core-tools-built-from REV` and a fresh
`--artifacts DIR`. Commit relevant source first, build matching Core tools, and
keep that revision fixed throughout each run.

| Receiver under `surface/tests/operations/` | Normal-route flags |
| --- | --- |
| `settlement/nested/source/integration/public_check.py` | none (omit historical `--closed`) |
| `settlement/control.py` | `--planned --provider-scoped --public-source --source inferred` (also `explicit`) |
| `settlement/control.py` | `--planned --provider-scoped --public-source --source generation --generation` |
| `settlement/control.py` | `--planned --provider-scoped --public-source --source ambient --ambient` (also `--ambient-refusal`) |
| `settlement/nested/continuations.py` | `--source --provider-scoped --public-source` |
| `split/control.py` | `--nested-source helper --public-source` (also `helper-refusal`) |
| `settlement/nested/source/ordering/check.py` | `--candidate scoped-branches --public-source` |
| `settlement/nested/source/edits.py` | `--provider-scoped --public-source` |

These routes require actual normal-tool receipts and have no internal-loader
fallback. Their earlier closed preflights at `2f97d5c8`, `829a0e33`, `95c74f45`,
`fe2020f1` and `4c93ccb9` stopped at `S_BODY_SCOPE` before native execution. Those
historical runs remain boundary checks, not positive admission evidence.
