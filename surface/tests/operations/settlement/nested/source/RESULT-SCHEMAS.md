# Compact result schemas after the compatibility control

The explicit header plus named bindings is a qualified correctness control,
not the chosen public syntax: all four counted clients miss the minimum 2x
source target. See [its evidence and costs](named/README.md). This comparison
is exploratory. The public Surface loader and D56/C55 remain unchanged.

A result schema answers separate questions: which outputs exist, what each
means, which type/value supplies it, and how it lowers to ordered Core slots.
Repeating a schema in the header and every branch is one answer, not a semantic
necessity. A replacement still has to define those questions without losing
resource obligations or changing existing return membership.

## Relevant prior art

PureScript exposes a compiler-solved `RowToList` view whose entries are sorted
by label. This is evidence for deterministic type-level row ordering; it is
**not** evidence of a sorted native ABI, an ownership model or an agent-cost win.
[PureScript Prim.RowList](https://pursuit.purescript.org/builtins/docs/Prim.RowList)

Scala's named tuples retain significant positional order, while names are erased
from their runtime representation. Its named arguments separately permit
reordering at a call. These are distinct choices: adding names does not by itself
establish order independence, and names need not require a runtime dictionary.
[Named tuples](https://docs.scala-lang.org/scala3/reference/other-new-features/named-tuples.html),
[SIP-58 representation](https://docs.scala-lang.org/sips/58.html),
[named arguments](https://docs.scala-lang.org/tour/named-arguments.html)

The proposals below are Vive-specific applications to checked private exits,
not claims that labels, tuples or rows were previously unknown.

## Small comparison

| Candidate | Proposed source | Required ordering rule | Main unresolved cost or risk |
| --- | --- | --- | --- |
| Canonical labeled result row | `return (reused:1, revision:value, duty);` with no repeated header | Collect the complete result labels before lowering; order word destinations by a specified label ordering; bare duties never enter the word-result index | Labels become interface identities, so renaming one is a contract change; all branches must agree; adding an opaque duty must not move word results |
| Distinct value-return construct | An explicit result header followed by a marked value return such as `yield (1, value)` | Header fixes positions; the new construct is distinct from existing membership `return` | Header overhead remains; duties need a separate explicit representation; another keyword has teaching/repair costs |
| Ordinary local transfer | Bind or move into named locals, then use existing membership return | Preserve public local introduction order and exact word transfer; never inherit output order from provider discovery | Repeated binding and return names may cost more; transfer/copy meaning and branch joins need precise rules |

The illustrative spellings are not parser promises. Canonical row labels would
be semantic result fields, not ordinary alpha-renamable local variables. A label
rename would need a changed derived contract and caller repair where relevant.
Do not silently replace an explicit ordered interface with a sorted one. The
existing header form remains an ordering control.

Bare return lists must continue asserting membership under every candidate.
Inserting a nested call, moving an unrelated declaration or adding a new provider
duty must never convert a bare word return into a positional return. An explicit
new construct can require an explicit repair; it cannot silently reinterpret
previously accepted source. Independent native observations remain unchanged.

## Freeze before implementing the next candidate

- Permuting named bindings and reordering provider declarations preserve the
  declared word-result mapping; ordinary input declaration changes remain real
  interface changes and cannot be wished away.
- All outer success leaves agree on labels, word types and occupancy. Refusal
  preserves its separate full live frame; no implicit refusal result or default.
- Duplicate labels, inconsistent branch sets, same-source reuse, vacant sources,
  word-to-buffer provider changes and unreturned duties reject with locations.
- An unrelated provider's names cannot capture or rename generated result slots.
  Collisions with actual caller/frame slots require a precise rejection or a
  separately specified namespace, not opportunistic string mangling.
- Full-width provider words, allocator refusal, stale acknowledgement and forced
  callee exits repeat the existing independent observations and wrong-policy
  controls. Same-type value swaps still require behavioral tests.
- Count complete candidate files, explicit ambiguity repairs and the same shared
  context. Report preliminary spelling screens separately from qualified source
  counts, and retain failed candidates without presenting them as public features.

No representation allocation, new host grant, general record mechanism, physical
completion guarantee or aggregate efficiency claim follows from this comparison.
