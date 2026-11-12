# Sequential opaque families — independent S2 proposal

This is a **source-reasoned proposal**, not an approved implementation or a
qualification result. No compiler implementation was inspected; no compiler,
provider, Core, Reference or native command was executed by its author. Root
selects the next feature after review.

The five small literal Sources and [CASES.json](CASES.json) define two positives,
six focused misuse recipes and seven proposed behavior histories. There is no
new testing, provenance or audit framework.

## Proposed admission

`alpha.Numbers` and `beta.Numbers` are distinct canonical opaque Source types
in separate modules. Each uses the existing vector[word] provider and exposes
its own public retained-edit `fill`. P01's two helpers use count loops. P02
substitutes ordinary while implementations, retaining the exact same scalar
caller as an existing-profile neighbor. All new execution is still unrun.

The caller acquires alpha, fills/drains it, consumes it with alpha.release,
then acquires beta, fills/drains it and consumes it with beta.release. At every
point in every admitted path, at most one Source owner is live. A failed first
phase returns before beta's acquisition. During a beta trap the alpha owner has
already been consumed; only beta remains eligible for automatic cleanup.
Each count helper has exactly one retained-edit owner and invokes public
operations of its own family.

Both resource types have the same `buffer<word>` Core representation. This
never makes them the same Source type, authorizes a foreign provider binding,
or permits the destructor/owner identity to migrate across nominal families.
The proposed expansion is from a whole-graph singleton-family restriction to
multiple declarations used under the existing singleton-live-owner restriction.
It does not expand the live-owner budget or select a new ownership model.

## Independent behavior expectations

Input order is `first, second, seed, capacity, guard`; guard applies only to the
second helper. Success returns `Ok((first + second) * seed)` in Total 0..2142.
Failure payloads are 0 first acquire, 1 first fill, 2 first release, 3 second
acquire, 4 second fill and 5 second release. Release failure arms remain checked
even though the chosen provider histories do not force those outcomes.

H01–H07 cover empty phases, sequential success (35), second growth refusal,
first growth refusal with retained prefix, first acquisition refusal, a second
family trap after alpha is consumed, and second acquisition refusal. Expected
allocation requests derive from existing vector controls; their occurrence and
counts are unobserved forecasts. No native transport shape is selected here.
A future runner must adapt an observer to this five-input Result-returning
caller rather than silently reuse the earlier four-input Report observer.
Intermediate prefixes and lifecycle ordering are semantic predictions; the old
allocator observer cannot directly certify them.

## Six safeguards

- N01 substitutes a beta operation for an alpha operation in the **while-only**
  graph: expected nominal type refusal despite equal representation.
- N02 attempts beta acquisition while alpha is still live: remains refused,
  even if beta would immediately be released.
- N03 consumes alpha on a continuing edge: retains the custody refusal, with
  the unreachable guard removed so it cannot mask the intended diagnostic.
- N04 forges a provider binding for alpha in the application: visibility refuses.
- N05 adds an unused invalid beta body: full imported-source checking refuses.
- N06 tries to pop alpha after its explicit release: consumed ownership refuses.

The JSON codes are source-reasoned forecasts. Preserve any first failures and
review earlier legitimate diagnostics explicitly; do not change traversal only
to force these hypotheses. Refused programs must never become admitted merely
to match a proposed diagnostic.

## Why it matters beyond any individual protocol

An agent can compose two independently owned collection libraries in successive
stages without flattening their types or moving policy into a resource's module.
Examples include parsing one owned work queue, finishing it, then producing a
separate owned output accumulator. More broadly, the same *research question*
arises for sequential file handles, sessions, transactions and codec states.
This packet admits none of those new providers: it isolates the general
composition principle using an existing, controlled vector provider. It is
about canonical identity and checked lifetimes, not a special SSH contract.

Simultaneous owners, multiple providers, scopes, host/operation profiles,
ordinary Source owning results, native owner exports and broader resource
features remain excluded. No token, speed, binary-size, proof or full-language
completion gain follows from this proposal.
