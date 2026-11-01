# Proposed paired delta: named word-library outcomes

**Reviewed delta composed into paired draft.73/contract84.** Normal behavior
gates and retained evidence controls pass. Release checks remain pending; the
notes below preserve the reviewed obligations. Both maintained references are
authoritative. Stable VC/SF/RP identifiers and SSH/resource coverage are intact.

## Surface S-LIBRARY-001

Keep private explicit prototypes, public nongeneric Core procedures, ordinary
word formals, exact named input placement and explicit provider selection. Add
named sums containing exactly `Ok` and `Err`, with zero to three existing
numeric-domain/Bool payload fields each. Public or inferred prototypes,
outcome-valued inputs, generic/nominal/owner/loan/view formals and unaccounted
vacant formals remain outside the bounded word bridge.

Keep scalar `Result[A,E]` and its existing singleton reconstruction unchanged.
For a named sum, every declared field requires its own initially vacant Core
output on that ordinary exit, in Core formal order; an omitted singleton field
is not inferred. Empty alternatives contain no payload word. Both exits may
share formals, but each exit's full arity must match. Source declaration order
determines tags independently of Core's success/refusal edge.

Both lowerings copy inputs left to right into distinct call-local snapshots,
including repeated Source actuals; a Core body may change or consume its copies.
Snapshot every selected output before restoring/dropping temporary storage.
Validate all active fields, including ignored results, and zero inactive padding.
Transport remains the existing Source tag plus maximum payload width. There is
no automatic narrowing or general fixed-width source-type decision here.

Ordinary Core refusal constructs Source `Err`. Core Fault unwinds; an invalid
Source input or selected payload traps. Neither creates another ordinary error.
Native false leaves caller outputs untouched; the native boolean ABI does not
expose Reference fault diagnostics. An ignored or zero-input call is still
executed and checked. Existing lexical, domain, call-depth and emission budgets
remain explicit refusals, never silent truncation.

Only callable typed-storage lowering is extended. Standalone System emission,
borrowed bytes, general resource/concurrency and host value transport retain
their separate profiles. Existing bounded Source modules retain nominal
identities, visibility and dependency rules; qualify actual module/tool flows
rather than inferring them from a single-module internal emitter.

## Tools and Core companion compatibility

Actual check/API/context/edit routes select one consistent Source profile.
Inspection may expose a repair revision for invalid code; process success is not
language admission. API fingerprints are interface descriptions. Provider-bound
revisions cover complete loaded Source/Core closures, including private/unused
text and canonical targets. Checked Core queries do not freeze dependencies,
prove intent or grant foreign execution. Re-admit emitted Core and retain exact
declaring-module grants after any change.

| Shared contract | Review obligation |
| --- | --- |
| VC-003 | Preserve ordinary refusal, Fault and Source trap distinctions |
| VC-007 | Existing checked word calls/exports carry independent snapshots and sum transport |
| VC-012 | Preserve closed public types, module visibility, nominal identities and query scope |
| VC-013 | Existing native admission, exact private foreign grants, no diagnostic parity claim |
| VC-015 | Justify automatic translation, snapshots, payload guards and published carrier values |
| VC-018 | Preserve source causes and distinguish tool/query/type failures from program Err/Fault |
| VC-019 | Bound checking and retain fresh dependency/revision provenance; fingerprints are not edit tokens |
| VC-020 | Compose both maintained references and mappings; editorial parity is not execution evidence |

Core requires no new instruction, declaration form, representation, ABI, grant
or theorem. Its companion change should explain the newly qualified Surface
consumer of existing checked word calls, without widening System, owning host,
read-only Rust host or traversal/model profiles. Review the actual current Core
source before recording compatibility; this draft itself refreshes no lock.

Before composing the pair, qualify the frozen candidate tools/freshness/grants
and actual normal Source → Core → Reference/native controls. Preserve the old
closed baseline and failed runs. Then update both affected texts, shared profile
support/conformance mappings and change notes; regenerate both HTML editions and
run affected conformance plus reader checks. Editorial agreement alone is not
execution evidence or a native proof.
