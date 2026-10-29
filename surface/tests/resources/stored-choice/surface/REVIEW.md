# Review: observe the error contract before shortening it

A bounded Claude Opus 5.5 consultation at max effort reviewed public source
excerpts and the qualified inventory. It completed in one turn, with tools
disabled. It performed no source execution. This document records the parent
agent's disposition; recommendations are proposals, not implementation evidence.

## Accepted: the current observer loses distinctions

`entry.vive.inc` maps an ordinary `Err(code)` and a modeled Surface trap to the
same payload-free Core refusal. The facade currently reports code 1 at each
failure site. The 108 observations establish selected values, allocation behavior,
closure order and untouched host sentinels. They cannot establish error precedence
or distinguish that ordinary refusal from the trap at the host boundary.

Keep those records and claims at their original scope. Before a cleanup syntax
experiment, freeze a new lossless observer for the actual Surface tag/payload
ABI. It must separately report `Ok(value)`, `Err(code)`, trap and timeout, with
ordered cleanup events and distinct failure codes. Give the independent Core
control the same observable domain and error contract. Do not remove an adapter
from the token count while silently moving its policy into the observer.

## Accepted: test an explicit failure-scope candidate next

The leading candidate is an explicitly marked lexical acquisition that expands
to existing nested owner matches. It would select cleanup on early **failure**
exits while keeping successful resource consumption explicit. It must not change
unmarked source or reinterpret `resource … using finalizer` by itself.

No spelling is selected yet. Before implementation, specify all of the following:

- An explicit error policy, with no default: preserving the primary error and
  replacing it with a cleanup error are different choices. If several finalizers
  fail, state which error is returned and in which order cleanup continues.
- Exact compatibility of the function's error type and each chosen finalizer's
  error type. No implicit narrowing; a discarded cause must follow the explicitly selected policy.
- An owner-free acquisition-refusal arm. A failed choice constructor returning
  its original owner still needs an explicit match; propagation cannot discard it.
- The current two-owner bound, innermost-first cleanup, authored source spans,
  explicit success consumption and separate trap behavior. Cleanup failure during
  a trap must not manufacture an ordinary result.
- Expansion checked by existing custody analysis and real Core admission, plus
  independent behavior tests. Source rewriting alone proves no preservation.

The initial candidate should cover statement-level propagation and explicit
failure returns, excluding expression-nested propagation, loops and new owning
return representations. Freeze old positive/refusal diagnostics and emitted
programs as regression controls before introducing an opt-in experiment.

## Deferred: wider binding and owner-result mechanisms

Closed nominal arguments for Core instances could remove the wrapper portion
of the facade. The existing implementation substitutes `word` only. A wider
candidate needs positional substitution, canonical type identities, recursive
scope/host/dependency admission, explicit budgets and matching Core checks.
The review estimates only a small saving for this fixture; measure it first.

Immediate heterogeneous owning outcomes are another separate candidate. A
`choose` refusal edge can denote a valid right payload, so treating it as an
ordinary propagating error would lose that owner. Require an exhaustive immediate
match and prevent unsupported storage, copying, argument passing or propagation.
Current real descriptor resources have `hostOwned: false` in the checked query;
they do not justify admitting host-owned types through this path.

Consuming Surface helpers require an explicit trap-custody contract across the
call boundary. They must prevent double finalization after consumption and avoid
recursive cleanup traps. General stored owning sums and the inline representation
remain deferred. Generated facades cannot invent arm dispatch, error codes or
refused-payload disposal from occupancy masks alone.

## Corrections and evidence limits

The review suggested that all three construction steps might refuse and that
the library's retry labels could hang under arbitrary injection. That overstates
the current allocator profile. `Reference.request` succeeds without an attempt
when the requested extent is zero. `Representation.store_one` executes the real
put into a vacant one-element buffer, and `consume_one` establishes the selected
take/release sequence on well-formed private carriers. Do not invent refused
zero-allocation/put events or report a reachable hang from those labels alone.
Timeout detection and malformed-carrier admission controls remain useful.

The review's dependency hash-pinning suggestion is retained as an open design
lead. No new source-hash scheme is adopted here. Fresh declaration queries,
actual source/tool revisions and stale-behavior controls remain separate; matching
types do not certify provider intent. Query tools must keep unknown metadata for
inspection. Any stricter lowering admission for new dependency facts needs its
own versioned contract and must preserve the query-only behavior.

The source goal also has a denominator limit. With 1,938 fixed shared tokens and
404 unique Core tokens, even zero unique Surface tokens would give only
`(1938 + 404) / 1938 ≈ 1.21×` in that complete inventory. The 2× gate therefore
needs a representative task suite and explicit reuse/context scenarios. This
fixture remains a capability and trend control. Neither the proposed scope sugar
nor removing the facade alone can pass the whole-agent minimum here.

## Next execution gate

Freeze the new lossless histories before their receiver: distinct acquisition,
operation and finalizer errors; both finalizers failing; allocation denial;
trap during a two-owner scope; zero-valued errors; and preserved returned owners.
Use a Reference-executable scripted twin beside real native descriptor observers.
Only after that baseline qualifies should a bounded opt-in syntax experiment
begin. Broader task-token work and finalizer-policy choices stay explicit.
