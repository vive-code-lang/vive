# Private checked host projection groups

**Informed preimplementation proposal.** No compiler/parser, Core/Reference,
native program or tokenizer was run to author this packet. It follows the
qualified refutable-binding/module experiments; it predicts no token ratio.

```vive
sum CountRead { Err, Ok(Count) }
core {host_order_count,host_index_count}->CountRead;
```

The group requests private exact-name bindings from the current checked Core
provider. It removes repeated physical parameter declarations, while keeping the
Source result/domain contract explicit. The result name and procedure names
have no special semantic meaning. A returned Core word is still checked against
the declared Source domain or Bool before handling its produced alternative.

## Contextual syntax and declaration identity

Recognize `core` followed by `{` only at declaration position. Do not reserve
`core` globally: ordinary `core(...)` functions, domains named core and existing
`= core` targets retain their grammar. The group has a nonempty comma-separated
list of bare procedure names, `->`, an explicit Source result type, and `;`.
There are no member aliases, qualified members, generic arguments, wildcard
selection or `pub` groups in this slice. Existing Source type resolution applies
to the explicit result; this syntax does not infer it from Core words.

Reserve each member in the ordinary declaration namespace during parsing,
including against declarations appearing later and members of other groups.
Keep its original token for diagnostics and source provenance. The contextual
marker itself does not declare an additional function named core.

Each successful expansion is an ordinary private bodyless Function: exact Core
procedure name, metadata-derived host parameter name/type, explicit view mode,
the authored result annotation and no explicit instance target. Group members
remain private after module linking. Existing public Surface wrappers may call
them; no direct public adapter or re-export is introduced.

## Physical profile and semantic limits

For every selected procedure, require exactly:

- One nongeneric public procedure in the checked provider, with no type/key/order
  parameter list or unsupported family specialization.
- One incoming `host-record` formal, retained and `val` on both ordinary exits.
  Its checked identity and complete transitive public schema require exact
  Boolean `hostView:true`. Parameter names must be unique, representable Source
  names, not reserved words. Preserve declaration order in the binding plan.
- One vacant ordinary word output present only on success; no ordinary error
  payload. There are no other formals, incoming words, owners, origin-dependent
  loans, slices, bytes, pending duties or writable host inputs.

The explicit Source outcome follows existing structured host-call rules: exactly
Ok/Err alternatives with payload arities matching the physical exits. One success
scalar field and nullary Err fit this profile. The existing supported numeric or
Bool payload rules apply. Narrower explicit domains remain legal and retain their
guards. No rule infers Count from a getter name, proves that a word represents a
length, or removes a check because metadata says word.

Missing/duplicate procedures, mismatched kinds/masks/arity, absent authority and
unsupported profiles refuse before a usable binding is published. Synthetic
metadata tests are consumer-refusal controls, not claims that Core admits those
malformed declarations. Well-shaped metadata alone does not authenticate an
arbitrary forged reply, field-only behavior, purity or a coherent host snapshot.

## Expansion lifecycle

Parser records raw group members and result syntax, without querying Core or
manufacturing types from runtime observations. Expand only from the freshly
supplied checked provider interface, using one shared helper:

1. In Graph checking, after parsing the complete source graph but **before global
   host preflight, special-profile routing and linking**, expand each module's
   groups. Private unused groups still contribute host roots to mixture checks.
2. In direct/import-free Checked preparation, expand after parse and **before
   initialization/prepare_hosts and signature inference**. Graph's import-free
   fast path reparses source, so a Graph-only expansion would be lost.
3. Normal linking qualifies Source outcome identities and preserves exact Core
   targets; normal `build_host_schemas`/`bind_host_outcome` validate authority and
   produce existing OutcomeCall plans. Ordinary call/guard/tag lowering remains.

Each check starts from raw declarations and the current provider. Do not reuse
expanded functions across provider changes or reconstruct schema/visibility from
Core source text. Groups and their generated signatures stay within existing
bounded compiler work; there is no select-all expansion. Context replies retain
the derived private signatures as Core bindings and their group origins; no
editable synthetic body or new API hash is introduced.

Provider-aware revisions must bind the same complete Source graph and ordered
Core source snapshot as existing edits, including private/comment changes.
Core admission/export remains separate: a successful Source check does not prove
native target support, foreign grants, provider behavior or safe host construction.

## Frozen fixture scope

`program.vive` has one dispatcher with an explicitly typed scalar mode and two
explicit public host views. This ordinary public scalar does not permit scalar
input inference for catalogue members. `cases.json` embeds the exact-prototype
control by replacing only the group line; public full/selected APIs and ordered
Core input/output contracts must match between isolated treatments.

Thirteen literal histories cover zero/one counts, the valid Count maximum,
selected overflow, both nullary errors, valid/invalid discarded results and
empty-Order short circuit before a bad Index getter. Inputs, original P/H and
diagnostic replacements are pinned; reuse the existing one-body provider fixture
builder. No huge allocation or policy loop is needed. The packet explicitly
defines its own CountRead nullary Err, distinct from the older policy's Err(0).

Five further source controls are admission-only, and two legacy controls are
parse-only. Renamed outcomes, narrower domains and Bool prove that no spelling
supplies meaning. Their prospective observations are follow-up data, not extra
runtime qualification counts. Imported public wrappers preserve private members.

`rejections.json` keeps Source refusals, synthetic metadata controls and tooling
freshness controls separate. Source/code values are authored expectations, not
measured diagnostics. Review/freeze this packet before implementation; retain
failures and explicit later fixture corrections without changing answers.

Count complete group/domain/outcome/provider/host/import/setup costs and compare
the compact Core control with equal reuse. Tool freshness, observed call traces,
broader resource contracts and native refinement keep their separate evidence.
Shorter declarations alone establish neither the minimum 2× goal nor completion.
