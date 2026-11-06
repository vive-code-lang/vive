# Preimplementation review decisions

Independent manual author: Shahzad/Codex-Owner-Scope-Oracles. Independent
contract/implementation reviewer: Shahzad/Codex-R2-Contract-Review. Integration
owner: Shahzad/Codex. Authoring began at `b9856e35b`; the compiler is unchanged
at published recovery checkpoint `a96068287`.

All 34 original literals agree by manual reasoning. Source, Core, Reference,
native and tokenizer execution are unrun. The three renamed-Lease rows remain
conditional on their matching provider and transport. No literal was derived
from compiler output or changed during review.

The eligible R2 slice is the existing normal count/owner and marked-loop scope
intersection. Count inside a scope can become positive; scope acquisition
inside an active loop remains closed. Complete parsed authority, one resource
family, exact custody and all existing profile exclusions remain mandatory.
Count-tail sharing, new error mapping and flow-sensitive contexts are not part
of this admission change.

Diagnostic predictions were deliberately resolved before implementation:

| Case | Selected prediction | Reason |
| --- | --- | --- |
| N07 scalar shadow used as owner | `S_TYPE` | Ordinary argument typing precedes custody; equal spelling grants no identity. |
| N09 matched retained-error finalizer | `S_LIBRARY` | A `take` prototype cannot bind an error exit retaining the owner. Admit the matching Core provider first. |
| N10 dynamic Result returned while owner live | `S_RESOURCE` | Existing scope settlement recognizes supported explicit failure forms; the remaining ordinary return abandons the owner. The draft's `S_SCOPE` prediction was corrected by source review. |
| Public or imported owner/count graphs | `S_RESOURCE` | Preserve R1 complete-graph preflight priority before older marked-while dispatch. The draft had copied a while-only `S_SCOPE` prediction. |
| Incoming owner on a marked function | `S_SCOPE` | Retain the existing marked-function restriction. |

Pending/operation, builtin host/span and explicit resource/public owner/owning
sum exclusions retain `S_OPERATION`, `S_VIEW` and `S_RESOURCE` respectively.
Raw control-profile count syntax remains `S_UNSUPPORTED`. These are frozen
predictions, not observed candidate diagnoses. A disagreement requires explicit
review, never acceptance of a later missing-provider or parser error instead.

The added zero/positive unused-marker and unused-helper refusals isolate a
partial-patch risk: deleting only the global exclusion can leave loop markers
unexpanded, with no later use to expose an unknown name. Current admission
prevents that path. The eventual checker must reject it before publishing
products, and no raw marker may survive expansion.

Whole-assignment propagation, worker traps and endpoint capture/guard additions
are a separate informed preimplementation cohort. Preserve the original 34
matrix and five templates rather than relabelling additions as original cases.
Matching providers and typed transport are prerequisite implementations, not
application oracle generators or evidence that the language feature works.

Preserve legacy CONTROL selection for no-count failure scopes, including linked
paths. Only complete parsed preflight selecting count/resource composition may
forward the actual normal Source profile through scope parsing, preparation and
final rechecking. Unconditional forwarding could change Bytes/Words parsing,
experimental nominal classification or diagnostics outside R2. No-count byte
windows and host/resource mixtures are not newly admitted by this plumbing.

For the new unused-marker count refusals, locate the diagnostic at the authored
`using` token. Existing while-only diagnostic locations remain compatible. The
old blanket count/scope baseline is separately located at its count header.
