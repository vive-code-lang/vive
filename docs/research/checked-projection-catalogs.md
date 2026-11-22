# Checked projection catalogs: remove repeated facts, preserve new meaning

The original source review below follows the six-arm
[compression experiment](../../surface/tests/host-ordering/algorithm/ablation/README.md).
That experiment now has qualified behavior and exact counts, with a negative
complete-scope result. Its proposed private host-only follow-up is implemented
as [S-CATALOG-001](../../surface/tests/projection-catalog/README.md): 13 frozen
histories pass 52 Reference/104 native observations at matching source/Core tools
`7856338a35da40cf8fd55fe1b848b29c2759f520`. The two frozen public-tool histories
separately pass 21 actors/125 guards. Broader editor/context qualification and
whole-agent costs remain open. A fresh 23-history G/E/K control now passes
115 Reference/230 native observations. Its [qualified exact counts](../../surface/tests/projection-catalog/accounting/README.md)
are group 157/159 root and 1,093/1,096 complete versus compact Core 251/252 and
1,187/1,189, below 2×. Group reuse saves 9/11 tokens over explicit prototypes.
Broader projection forms below stay proposals; no aggregate efficiency, speed
or backend commitment follows from this small diagnostic.

Source review: `2e32be4ddd3533cb0b05dd11f57c64021ea4e85d`, specifically
`surface/compiler/{host_schemas,core_calls,host_views,modules}.py` and the
frozen ordering source, wrappers and ablation plans. This was a read-only
contract review; no new language, tokenizer or native probe was executed.

The current boundary repeats physical facts across Core getter declarations,
Surface prototypes and public forwarding helpers. These facts are candidates
for checked reuse. Surface's additional meaning still needs a declaration:
Core `word` alone cannot establish `Count`, a Boolean interpretation, a nominal
outcome, an error policy or the meaning of a getter.

## Preferred experiment: a checked signature projection

Select exact procedures from a freshly admitted Core declaration catalog. Derive
only their formal names/order, host kinds, occupancy, retained `val` access and
complete selected host schema. Author the missing Surface semantics once:
which word inputs use which domain, which procedures return `CountRead` versus
`BitRead`, and how success/error alternatives map to the physical outcomes.
Resolve a closed signature before checking any caller. Never infer access or
ownership from the caller's usage, a procedure suffix or a getter body.

Start with only `host_order_count` and `host_index_count`, sharing the existing
`CountRead` semantic declaration. They need no word input role inference. Keep
the same fallible word result and produced-payload range guard. Later add path
length and Boolean groups only after independent accepted/rejected controls.
Keep this trial private to its Source module initially; public adapter exports
and imports are a separate language decision, not an incidental generator step.

Existing implementation points provide a bounded route:

- [Selected host schemas](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/host_schemas.py) already check
  authority and complete transitive fields without granting construction.
- [Host outcome binding](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/core_calls.py) checks the
  physical call contract and produces `OutcomeCall` plans. Reuse this admission
  path and existing guard lowering rather than bypassing them with generated C.
- [Module bindings](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/modules.py) preserve lexical names
  separately from checked provider identities. Existing prototypes must remain
  private; generated catalog entries must obey this rule until a separately
  specified public binding feature exists.
- [Host preparation](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/host_views.py) rejects unsupported
  explicit host forms. A catalog cannot silently broaden this authority.

A valid metadata shape is not proof of a trustworthy query. The current checked
Core query, exact source closure and freshness checks remain required. This
proposal does not prove getter meaning, purity, call count, snapshot coherence,
FFI lifetime or native correctness. Runtime checks at the boundary remain.

## Alternatives and tradeoffs

| Alternative | Redundancy removed | Additional obligation |
| --- | --- | --- |
| Checked signature projection | Repeated physical signatures; explicit semantic groups stay authored | Resolve closed signatures, preserve nominal identities and invalidate stale catalogs |
| Public checked adapter declaration | Private prototype plus public forwarding-body pairs | Specify public binding/export behavior; physical and semantic duplication remains |
| Single-source path catalog | Generate both Core getters and Surface bindings from approved paths | Qualify the generator, path semantics, imports and generated artifacts independently |

The public-adapter option is a useful smaller control, but current module rules
reject it. The single-source option could address provider-body duplication;
start with slice length if later evidence justifies it. A direct typed Boolean
getter selects a stronger interface and belongs to comparison B, not to a claimed
improvement over the same fallible-word comparison A.

## Independent qualification before adoption

Freeze source cases and literal outcomes before implementing the catalog:

1. Refuse wrong roots, output arity, occupancy, missing `val`, duplicate roles,
   incomplete host authority and ambiguous or absent procedures.
2. Refuse owners, loans, outstanding duties, generics and unsupported mixtures.
   Do not silently reinterpret these through the simpler host profile.
3. Keep oversized Count/Boolean results trapping, including discarded values;
   preserve nullary ordinary errors and short-circuit skips as distinct outcomes.
4. Exercise same-shaped role permutations against asymmetric input records.
   A matching ABI alone cannot detect the wrong `Order`/`Index` role.
5. Edit and retarget catalogs/providers without changing public API shape;
   stale selections must refuse or refresh through checked admission.
6. Preserve nominal identity between equal-bounds domains and equal-shaped sums.
7. Check complete and selected module APIs in their own scopes, including the
   documented first-import namespace migration.
8. Run actual Source → emitted Core admission → Reference → native observation,
   with independent explicit declarations as controls and the existing host,
   allocator and unchanged-input observers. Treat mutation controls separately.

## Fair costs and decision gate

Charge the catalog definition, selection rows, imports, any generated interface,
provider/host closure, discovery and repairs. Distinguish a smaller client from
a smaller complete task and cold setup from reuse. Generated text is still
part of the compiler/deployment path; it does not disappear from the accounting.

Compare against compact Core A importing the same getters directly. Core need
not adopt an unnecessary catalog, duplicate a common companion or spell out a
less capable interface merely to improve Surface's ratio. Keep the original
negative A0 result, exact module controls and equal factoring. Separately measure
compile work and native output before making performance or size claims.

Adopt only if independent behavior and freshness remain intact and measured
complete costs justify the added language/compiler mechanism. Otherwise retain
the smaller explicit interface or change the proposal. The minimum 2x gate and
larger whole-agent goal remain open.
