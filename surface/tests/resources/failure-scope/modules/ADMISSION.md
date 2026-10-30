# Proposal: ordinary private-module failure scopes

**Historical proposal, fulfilled in paired `5616ea4a`, contract78.** The text
below preserves the intended boundary and expectations frozen before the
normal gate changed. Read [S-OWNER-012](../../../../spec/SPEC.md#s-owner-012)
for the current rule and [the qualification guide](README.md) for exact receipts.

## Intended extension

Permit the existing bounded synchronous failure binding in a private resource
module imported by a closed scalar wrapper. Permit the same binding in a root
module with ordinary imports. This changes module admission, not the spelling
or cleanup policy of `using keep` / `using replace`.

Canonical linking happens first. It resolves every type, call and finalizer in
its defining module. Expansion then uses the existing typed planning phase and
complete ordinary typing/custody recheck. There is no new Core instruction,
calling convention, hidden owner, runtime closure or execution grant.

Keep these limits:

- Every resource in a marker-bearing graph remains private. Public wrappers
  transport closed copyable values. Private prototype/finalizer access does not
  become available through an import alias.
- Each marked function has a scalar Result, one explicit policy, no incoming
  owner and at most two simultaneously live synchronous owners. Existing loop,
  nested-expression propagation, pending-duty and mixed-policy refusals remain.
- Acquisition refusal owns no new resource. A finalizer consumes on both ordinary
  exits. Finalizer and function error contracts match exactly. Invalid provider
  payloads still trap even when `keep` would discard an ordinary cleanup error.
- An imported acquiring helper cannot hide an additional acquisition behind a
  live caller owner. Unused loaded declarations still undergo checking.
- Generated names avoid every loaded module's authored names. Origin spans,
  exact nominal identities, graph/source limits and the shared 8,192-node
  expansion limit remain enforced.
- The final graph freshness check includes unused/private imports and canonical
  retargets. It is not an atomic multi-file snapshot or provider-behavior proof.

## Normal-tool contract to freeze before switching

The [prospective cases](public-cases.json) are distinct from the historical closed
gate in `cases.json`. Do not rewrite old receipts as successful normal admission.
Reuse the exact module fixture and independent policy histories; the internal
and normal routes must not use different semantic checkers.

For replacement and preservation, exercise actual processes for `check`, selected
`api`, all three context formats, and inline/shared `emit-core-export`, using both
declaration-query engines. Check canonical public domains/results and absence of
private owner/prototype names in the API. Context must retain authored bodies,
defining-module finalizers and explicit omitted behavior. Source/auto replies
still include complete captured source and revision boundaries.

Normal module checks report successful Surface validation with Core admission
not run. Actual generated Core/native execution remains a separate receiver.
Normal scope metadata must say admitted, while the explicit internal flag can
retain its experimental label. The older standalone flag grants no additional
authority beyond the newly admitted normal module profile.

Run all privacy, nominal, both-exit finalizer, caller-custody, unused-invalid,
mixed-policy, source/retarget and budget refusals through the applicable normal
entrypoints. A retaining-finalizer provider must refuse between two accepted
snapshots after exact restoration; unchanged public signatures cannot bypass the
fresh binding check. Keep source diagnostics distinct from refresh/I/O failures.

## Provider-bound root editing

The provider-aware writer edits only a selected root brace body. Imported worker
bodies remain outside its write selection. Its combined revision must still bind
the entire Surface graph and loaded Core provider closure, including private and
unused dependencies. One accepted edit grants neither Core/native admission nor
provider execution authority.

Freeze this root-body edit for the test fixture before execution:

```vive
{
  if x == 255 { return Err(0); }
  return w.run(a,b,x,y,flow);
}
```

On input `[0,1,255,11,0]`, the unchanged root executes the ordinary two-owner
path. The edited root returns ordinary error zero before acquisition: zero
allocations, opens, releases and events. The literal after-edit oracle in
`public-cases.json` is independent of the compiler. Check both policies and
emitters, source maps, actual Core admission, scripted Reference and native
O0/O2/fatal sanitizers. A stale retry must refuse without a second edit.

Private/unused worker edits and equal-byte import retargets invalidate the old
revision even when the selected API stays identical. A changed Core provider
does likewise. Preserve scalar-only revision compatibility, error categories,
single-file publication, and response-failure-after-replacement limits.

## Paired compatibility review

| Rule | Required review |
| --- | --- |
| VC-003 | Error zero, exact errors and modeled traps remain distinct |
| VC-004 | Canonical owner identity and complete ordinary-exit custody |
| VC-011 | Defining-module terminal, both-exit consumption and explicit policy |
| VC-012 | Existing callable word ABI and declaring-module foreign grants |
| VC-015 | Ordinary rechecking plus finite execution, without a translation/native theorem |
| VC-018 | Lexical resolution, all-source hygiene, source maps and bounded edits |
| VC-019 | Whole-graph limits and complete evidence/cost accounting |

Surface's S-OWNER-012 standalone restriction would be deliberately extended to
this bounded private-module profile. Core's companion note would explain that
the expansion uses its existing calls, custody and word export; no backend rule
or authority changes. Review both specs and the compatibility mappings, preserve
all VC/SF/RP IDs and SSH, and rebuild both readers. Do not refresh the Core source
lock merely for a Surface admission/editorial change.

Before landing, preserve actual normal-process receipts, replay the unchanged
147/441 runtime matrix through the normal route, and rerun the admitted-policy
mutations. Run affected paired conformance and reader/navigation checks. Only
then replace the public gate. Complete reusable-library and agent-task costs
remain a separate measurement against equally concise Core controls; this
extension does not establish the minimum 2x token gate or general async cleanup.
