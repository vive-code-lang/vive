# Bounded normal word-call candidate

**Frozen before loader changes; a local loader draft exists, full candidate
qualification is unrun.** Preserve the qualified [closed tool baseline](TOOLS.md), internal
runtime matrices and their independent answers. A source flag change alone is
not admission evidence.

[candidate.json](candidate.json) contains two literal source modules with
opposite `Ok`/`Err` declaration orders, their Source/Core dependencies, an
independent host implementation, 27 tool/edit/grant cases and literal runtime
histories. Five Core fixtures pass their actual checker and declaration query.
No Source candidate probe or provider operation was executed in that preflight.

The first actual uncommitted tool preflight rejected the original source at
`S_VISIBILITY`: its imported module graph exported private domain/sum contracts.
That fixture omission is preserved at `fb5e040c`; its preflight remains failed.
[candidate-public.json](candidate-public.json) records a separate source profile
with explicit `pub domain N` and `pub sum Reply`. Its strict reader permits those
qualifiers only. All bodies, providers, 27 cases, runtime histories and control
pins stay unchanged. Preserve the visibility rule; do not relabel the original
source accepted or silently rewrite its freeze. Full candidate qualification
must record both the original contract and this explicit source profile.
Static grammar review also found Core's `#` comment spelling in the restored-
mtime Source case. [candidate-comments.json](candidate-comments.json) separately
corrects that one comment to Surface's existing `//` spelling, retaining
`E_STALE`, all other cases and every runtime answer. The Core-provider comment
still uses `#`. No lexer or language rule is changed to accommodate a fixture.
The subsequent `384da8a6` tool run stays failed after 17 freshness cases: its
bare-Bool return fixture expected `S_TYPE`. Reviewed existing checker code and
an unchanged no-provider control both require `S_RESULT` for a non-outcome
expression. [candidate-diagnostics.json](candidate-diagnostics.json) records that
one exact category correction while preserving the original, strict rejection,
no-publication requirement and all runtime answers. The compiler's diagnostics
are unchanged; this is not permission to weaken arbitrary oracle mismatches.

## Review and implementation boundary

The proposed [paired semantic delta](SPEC_DELTA.md) extends S-LIBRARY-001 with
private explicit named `Ok`/`Err` prototypes, each carrying zero to three scalar
fields per alternative. Reuse existing sum syntax, ABI transport and the
qualified word emitter. Keep scalar Result/singleton reconstruction separate
from exact named-sum field arity: an empty alternative invents no unit word.

Normal check/API/emission, context retrieval and provider-bound edit validation
must select the same admitted bounded profile. Keep the private opt-in/control
available for historical experiments. Do not add another user-facing syntax or
optimization flag, relax resource/view/generic checks, or change standalone
System admission. Existing owner scalar-retention rules remain separate.

## Frozen tool and freshness cases

For both source orders, qualify actual `check`, selected API, context, inline/
shared emission and provider-bound inspect/apply. Successful validation remains
`core_admission: not-run` until emitted Core is independently admitted. Context
is the existing script. Compare its structured/source/auto modes with complete
signature closure; retain the ordinary scalar command controls.

The literal cases require:

- One valid body replacement, exact next revision, untouched siblings and mode,
  followed by an `E_STALE` retry. The replacement is independently authored
  `Ok(n,7)`, not a body generated from a compiler answer.
- `E_STALE` for private/sibling/unused Source edits; provider body/private/unused/
  transitive edits; source/provider edits with restored mtimes; and equal-byte
  provider/import symlink retargets whose old targets remain intact. Reinitialize
  each independent case. Preserve old bytes/modes and no temporaries on refusal.
- Same API with a different body must produce a different provider-bound edit
  revision. Fresh emission/runtime observes the literal changed body or
  transitive helper, not a stale cached implementation.
- An incompatible but valid Core input-name change makes an old edit stale and
  a fresh Source check reject `S_LIBRARY`. Rename the identifier token, not every
  character `n`. Invalid Core source reports `S_CORE_REJECTED` before metadata
  can authorize anything. Query/build failures must never reuse stale facts.
- Injected, unbound and bare-Bool outcome bodies reject `S_SYNTAX`, `S_NAME` and
  the explicitly reviewed `S_RESULT`; source-only/API revisions reject `E_STALE`; selecting the bodyless
  prototype rejects `E_ENTRY`. Keep source and output artifacts unchanged.

Some operations can fail before a revision comparison. Preserve these frozen
categories rather than relabelling every failure stale. Existing editor
single-file publication and final-verification race limits still apply.

## Foreign boundary and runtime

The foreign fixture uses an actual private `foreign trusted nounwind` leaf and
an ordinary public Core wrapper. Source checking and declaration queries must
not execute the leaf. Native export refuses with no grant, the Source/wrapper
grant, or a different file containing identical provider bytes. Only the exact
declaring-module grant admits it.

Run the independent host at O0/O2/fatal ASan/UBSan with distinct output
sentinels. Ordinary host refusal becomes a valid Source `Err`; invalid returned
payloads trap without caller-output publication. The host counter verifies that
invalid Source inputs never call the leaf. Its ordinary error still returns a
Source value, distinct from an exported false/trap status. Reference cannot
execute trusted foreign leaves; retain that refusal rather than inventing
Reference/native parity for external code.

Retain all tools, actual queries, source/provider dependencies, before/after
bytes/modes, revisions/APIs, emitted Core/maps, grants, host/observer source and
observations. Add corruption controls. Replay the named declaration neighbors,
numeric arities, bounded Bool/zero-input, argument/snapshot, Fault and legacy
scalar/singleton controls at their original corpus freezes. The 576 deferred
wide raw-source cases stay deferred. No cost, native proof or deployment win
follows from admitting this feature.

The consistent loader selection has a local, component-tested draft. The
module adapter now forwards the same bounded word plan while retaining lexical
Core procedure identities. Four component groups accept three and reject 21
frozen boundaries, preserve the raw control and enforce existing public type
visibility. An uncommitted corrected-source preflight passes actual check/API/
context/inspection and both emitted Core admissions in both orders. All 1,012
Python tests pass. This is not the clean candidate freshness/grant/runtime gate.
The [actual tool/freshness receiver](../../../cross_layer/word_candidate_tools.py)
is implemented but unrun. It handles the 21 non-host/non-legacy cases separately
in both orders, plus complete normal tool baselines and both Core emissions.
Its first clean run at `4542589f` stays failed: the test wrapper incorrectly
expected JSON from silent successful `emit-core-export`. The receiver now checks
that established empty response and the actual Core/map artifacts instead of
changing the CLI protocol. No program behavior answer changed. The fresh full
tool retry remains unrun.
The `dee33aa0` retry also stays failed: after 18 freshness cases, its test wrapper
mistook an intentionally wrong revision token for changed source. A fresh
inspection of unchanged bytes must keep the original correct revision while
rejecting the supplied wrong token. That assertion is now explicit; neither
editor behavior nor the frozen refusal expectation changed.
The full runtime/host receiver status is recorded below; shared-spec edits
remain unimplemented. After qualification, compose both references/VC mappings and
regenerate their readers before public release; link actual issue acceptance
only when the authenticated GitHub relay supplies it.

## Current actual gates

The tool/freshness receiver now passes at `f2ba2ff4` with unchanged Core tools
`76574402`: 180 commands, both normal tool orders, 42 independent cases and four
emitted Core admissions. The three earlier receiver attempts remain failed at
their original pins. This gate executes no provider runtime and grants no release.

The [host receiver](../../../cross_layer/word_candidate_host.py) now passes at
`d262e6aa` / Core `76574402`: sixteen refused grant attempts, four exact grants,
four Reference foreign-execution refusals and 96 native observations across
both orders, both call strategies and O0/O2/fatal ASan/UBSan. Its 148 commands
retain the exact grants and independent host/observer records. Caller outputs
stay untouched on traps and invalid Source inputs make no host call. Its
observer separately rejects a false writer and verifies the counter schema.

The [normal runtime replay](NORMAL_RUNTIME.md) is implemented but unrun:
916 artifacts, 13,696 Reference and 41,088 native observations are planned from
the original corpus freezes. Complete evidence validation, normal declaration
neighbors and paired publication remain pending.
