# Bounded failure scopes: admission review

Normal standalone admission is implemented in paired draft.70 / contract72,
under [S-OWNER-012](../../../spec/SPEC.md#s-owner-012). The new public route is
qualified separately with `loader_check.py --normal` and `check.py --normal`
(for both `--source-suite original` and `--source-suite admission-neighbors`).
The [normal source contract](normal-cases.json) is frozen independently.
At matching `2d304fab` source/tools the normal tools pass 108 commands, original
runtime histories pass 945 native/315 Reference observations, and the extra
neighbors pass 651/217. [Tools](../../../../docs/spec/results/failure-scopes/tools.json),
[original](../../../../docs/spec/results/failure-scopes/original.json) and
[neighbors](../../../../docs/spec/results/failure-scopes/neighbors.json) retain the
actual receipts. `evidence.validate_normal` and `loader_evidence.validate_normal`
check completeness and independent expectations without relabeling older reports. The
proposal and pre-admission records below retain their historical scope.


**Review proposal; normal admission is still closed.** This document does not
change either paired spec. Core currently owns the shared spec/HTML/manifest
paths. The isolated implementation and full-flow receipts are in [README.md](README.md).

## Intended development rule

In the initial standalone synchronous-owner profile:

```ebnf
failure-binding = "using", ("keep" | "replace"), IDENT, ":=", call, ";" ;
```

The call must be a checked owner acquisition with owner-free ordinary refusal.
The marker matches its result, binds the successful owner, and selects failure
cleanup for the remainder of that lexical acquisition arm. A redundant postfix
`?` on the acquisition refuses. `keep` and `replace` are contextual policy words
at this statement position; existing resource declarations remain unchanged.

The function returns a scalar-payload Result with exactly the same error domain
as acquisition and finalization. The finalizer must consume its owner on **both**
ordinary exits. An admitted propagation or explicit `return Err(expression)`
snapshots its error, then finalizes remaining eligible owners inside out. `keep`
retains the carried error; `replace` takes the most recently observed finalizer
error. All admitted cleanup continues after ordinary refusal. Provider result
guards run before an error can be discarded or carried.

A consuming operation removes its owner before either exit. It is not finalized
again after ordinary refusal or an invalid returned payload. Trap cleanup settles
only the still-live owners and publishes no ordinary result. A successful return
with a live owner refuses; success consumption remains explicit.

This rule would refine the broader candidate S0 scope prose for one bounded
development profile. It would not implement general automatic scope disposal or
replace the library's general success/refusal/retry/pending contracts. Preserve
the generic S0 intent and the SSH example alongside other resource profiles.

## Boundaries to retain

The first profile is a standalone module with at most two synchronous marked
owners, no incoming owner parameters and one policy per marked function. Loops,
expression-nested propagation, dynamic Result returns while owners remain,
asynchronous/pending duties, automatic unmarked-owner settlement and owner-valued
refusal propagation stay excluded. Imported marker bodies need their own module
loader/identity qualification; the isolated parser is not that connector.

Expansion uses checked binding identity, collision-free generated names and the
originating source spans. It then constructs ordinary nodes and repeats complete
typing/custody without a planning callback. Keep the 8,192-node expansion bound
and existing source, call, frame and instruction limits. Incomplete preparation
cannot grant normal API/CLI/context authority or emission.

## Paired review map

| Contract | Review requirement |
| --- | --- |
| [VC-003](../../../spec/SPEC.md#vc-003) | Ordinary error zero differs from success and trap; exact error contracts, no conversion |
| [VC-004](../../../spec/SPEC.md#vc-004) | Unique live custody on each call exit; LIFO consumption and no duplicated cleanup |
| [VC-011](../../../spec/SPEC.md#vc-011) | Library-selected terminal remains explicit; candidate policy must not erase retry/pending duties |
| [VC-012](../../../spec/SPEC.md#vc-012) | Existing closed scalar export and declaring-module foreign grants stay intact |
| [VC-015](../../../spec/SPEC.md#vc-015) | Ordinary rechecking plus finite actual execution, separate from a translation/native theorem |
| [VC-018](../../../spec/SPEC.md#vc-018) | Source maps, authored-name collisions and scalar shadowing retain origin/identity |
| [VC-019](../../../spec/SPEC.md#vc-019) | Bounded expansion and complete cost disclosure; no whole-agent efficiency inference |

Core's companion description would record that this is a Surface expansion into
existing checked declarations/calls, with no new Core instruction, ABI, implicit
destructor, scheduler or host authority. Review both ordinary exit masks, not just
the successful signature. Keep the current source lock unless actual reviewed
Core interface changes justify its refresh. Preserve stable VC/SF/RP identities.

## Evidence before a normal-loader switch

The original isolated candidate qualifies five source forms, 11 isolated
refusals, 16 normal refusals, and the actual returned-owner refusal neighbor;
945 native and 315 scripted Reference observations pass. The common native/model
fields agree with their literal expectations. This does not establish arbitrary
provider equivalence, native fault recovery, general resource protocols or
whole-agent savings. The shared-join follow-up must repeat that exact matrix.

The separate [six source neighbors](admission-cases.json) now pass actual source
checks, and all three positive bodies pass 651 native/217 scripted Reference
observations at matching `0e946b28` tools through both lowerings and independent
manual controls. This covers policy identifiers and scalar shadowing under both
policies, with the unchanged literal histories and malformed provider errors.
The original 945/315 receiver also repeats unchanged on that pin. The new
[evidence format](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/failure-scope-admission-neighbors.json)
remains separate from the original closed-loader evidence.

Before normal admission, test marker-bearing imported-body refusal and unchanged
unmarked behavior through the intended loader.
Run normal `check`, API/context and both callable lowerings against the intended
profile, including stale edits and exact foreign grants. Do not promote an
experimental result label into admission or silently alter the original closed
loader evidence; retain its historical pins.

Then update both paired references, EBNF, compatibility entries, changelog,
positive/rejection fixtures and generated HTML together with the loader change.
Run paired write/check/affected conformance plus the actual full-flow receiver.
Reader/navigation edits require their normal browser/site checks. Measure source,
shared bindings, context, expansion and backend costs, with complete agent tasks
remaining a separate S3 gate. Syntax freeze remains beyond this bounded admission.

## Core review disposition

Core reviewed published `dfebf86f` and supports the bounded both-exit consumption
and invalid-error trapping semantics. Its independent declaration mutation
returned the input owner on refusal and was rejected at `take`. The reviewer
also reported 72 GCC/Clang and 36 scripted Reference observations for two added
families: invalid outer-finalizer Err(5), and invalid consumed-take Err(5) while
the older owner's cleanup could refuse. Output sentinels, actual descriptor
settlement and zero model-held bytes remained correct in that peer run.

The [original packet](peer-holdouts/README.md) is now preserved separately. A
local replay at `534f9b25` passes all 72 GCC/Clang and 36 Reference rows, matching
the original independent full stdout. These finite local executions are not a
public-admission approval. The shared-join candidate has its separate matching
`a3b9f571` local matrix. Complete costs, normal API/context admission, affected
paired documentation and broader resource guarantees remain separate gates.

## Internal loader qualification

The internal candidate at `74e942a6` passes eight actual declaration-backed source/API/context forms, 16 Core admissions, four source refusals and 15 same-path finalizer snapshot commands. The snapshot consumes on success and refusal, then returns the owner on refusal, then restores the original body; all check/API/context/export paths reject the retaining state at `close_choice`. Imported markers refuse at their authored source. Accepted function-body spans serve every context format without a second parse. Stale graphs refuse, prospective overrides leave disk unchanged, and the resource editor remains closed. [Receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/failure-scope-loader.json). Normal admission still needs the coordinated paired change.
