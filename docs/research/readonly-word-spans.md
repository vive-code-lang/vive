# Read-only word spans at the Surface boundary

**Bounded development connector qualified.** Tracked by
[#303](https://github.com/vive-code-lang/vive/issues/303). The selected trial is
`view input:Words`, forwarding one whole synchronous Core span. Implementation
`07f7fd7ed` now passes independent Source/Core/Reference/native, physical-host,
editor/freshness and admitted-counterexample gates against integrated Core
borrow lowering `3599b2de7`. The [qualification guide](../../surface/tests/libraries/word-spans/README.md)
retains exact scope, receipts, pins and failed receiver attempts. Production
syntax, domain-indexed spans and collection loans remain open; this does not
choose numeric defaults or add a generic type system.

The initial source inspection was pinned at
`4dc16eb0873ddb206ccdc9f9f693b95c2c6ec165`. That inspection used existing Core
declarations and was not Surface execution. The following design rationale and
original acceptance requirements remain intact.
## Start with an honest carrier contract

The first candidate borrows one synchronous whole-root span carrying **every
unsigned 64-bit word value**. It promises no narrower element domain. Existing
Surface scalar inputs and returned fields retain explicit domains and guards.
Current scalar domains remain bounded by `2^32-1`; this connector does not widen
them. High-bit words may occur inside the carrier, but a selected high-bit
scalar result traps, even when ignored. A maximal-word index belongs to a direct
Core control or a rejected Source entry input, not a valid current Source scalar.
The fixed word representation belongs to this Core/host boundary; it does not
choose Surface's default arithmetic or authorize reinterpretation of bytes.

Allow whole-root forwarding through bounded acyclic helpers and private checked
Core prototypes. Initially exclude Source subspan syntax, multiple roots,
byte/span mixtures, stored or returned views, mutation, resources and general
polymorphism. A separate contract can extend these later. Do not widen admission
merely because Core supports a richer operation.

## Element validity is observable

A hypothetical `Span[D]` ordinarily promises that every readable element
satisfies `D`. Checking returned scalar payloads cannot establish that promise:
a callee may inspect an unselected element, branch or perform an effect using
it, and never return it. A valid output says nothing about those other reads.

| Policy | Input promise | Validation and cost |
| --- | --- | --- |
| Full-range word carrier, recommended first | Each live element is a Core word; no narrower domain | Existing physical host checks, with no element scan; each returned Source field is checked against its own declared domain |
| Checked semantic-domain span | Every element satisfies `D` before body effects | Validate all elements, generally O(n), unless separately justified evidence permits elision |
| Host-certified semantic-domain span | The host guarantees every element satisfies `D` | An explicit trusted contract or unsafe constructor binds the exact backing, range, lifetime and protection from mutation |

For input `[7,256]`, selecting index zero into a `0..255` result should return
seven under the full-range policy. Selecting index one should trap at the
returned-field guard, after any preceding provider effects. A semantic byte-domain
span could instead reject both inputs before provider entry. A full-range
provider may inspect 256 and return seven; that remains valid.

A checked-on-demand read API is another possible contract. It must not imply
whole-span validity or let an opaque Core callee assume it. Proving that a
callee reads only certain indices would need a separate analysis and dependency
invalidation. Neither shortcut is part of this first proposal.

## Reuse the exact Core interface

The existing [host entries](../../core/bench/read-span/host/entries.vive) expose:

| Procedure | Live inputs, retained on both ordinary exits | Vacant output, live on success |
| --- | --- | --- |
| `read_at` | `words:span`, `index:word` | `value:word` |
| `count_words` | `words:span` | `length:word` |
| `retry_cap` | `intervals:span`, `attempt:word` | `cap:word` |

The declaration query reports these as nongeneric and unconstrained, with
`loanFrom:null` on each incoming span. That describes an incoming retained view;
it does not make arbitrary returned loans independent. `retry_cap` refuses an
empty schedule and otherwise clamps to its final element. An exit mask does not
prove that an arbitrary procedure cannot fail or perform effects.

[HostABI](../../core/Vive/Core/Native/HostABI.lean) maps a span to
`const uint64_t *` and a `size_t` **element count**, distinct from a byte view's
byte count. Keep existing named-result ordering and pointer-result publication
as the initial control. Optional result carriers remain separate experiments.
The [runtime](../../core/runtime/vive_core.h) checks count-to-byte representability,
nonempty input alignment, address ranges and conflicting output overlaps. Existing
entry-specific extent optimization remains Core policy.

The existing caller contract requires initialized, readable storage that stays
live for the call, and aligned writable result slots. Pointer range checks do
not establish allocation provenance, writability or result alignment. This
proposal additionally requires the host and providers not to mutate the input
during the synchronous call, including through aliases. That is a proposed
adapter obligation, not a temporal freeze established by `const` or exit masks.
Core's ABI permits borrowing the original storage. The
[Reference fixture](../../core/bench/read-span/host/Reference.lean)
uses `HostInput.span` over `Subarray UInt64`, preserving its start and count.
The existing [Rust binding](../../core/Vive/Core/Native/RustBindings.lean) uses
`&[u64]`; that supplies a lifetime and initialized elements under Rust's rules,
not a narrower application domain.

[Core's span tests](../../core/bench/read-span/README.md) are prior evidence,
not Source qualification. The [search library](../../core/std/search.vive) can
follow later, with sortedness addressed explicitly rather than inferred from
span validity.

The original Surface boundary admitted exactly `kind:bytes` in
[`bind_byte_outcome`](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/core_calls.py). The new separate
`bind_word_span_outcome` keeps `kind:span`, element counts and explicit Source
availability distinct; raw/internal byte flags cannot authorize it. Explicit
[collection instances](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/core_instances.py) also exclude
span/reference/slice shapes. Shared implementation machinery may be useful,
but keep source identity, physical representation and count units exact.
Do not make the new connector pass by erasing its type to bytes.

## Freeze behavior before admission

Author literal expectations independently of the compiler. Preserve four
distinctions: ordinary provider error, Source domain trap, host-entry refusal
and Core Fault. Source checking and rejected mutations are not runtime evidence.

- **Values and domains:** empty/nonempty roots; zero, high-bit and maximal words;
  last and absent indices; nonzero host subarray origins; `[7,256]` cases above;
  invalid scalar inputs and out-of-domain returned fields, including ignored
  results. A narrow length result remains guarded too.
- **Effects and faults:** freeze left-to-right arguments, helper entry and
  provider-event prefixes. Keep effects preceding a returned-domain trap.
  Reference must retain a provider Fault's source anchor; the native Boolean ABI
  can check failure/publication, not that diagnostic. Scripted foreign observers
  need their exact declaring-module grant; pure Reference and native traces
  remain separate evidence.
- **Physical admission:** zero-length null input; rejected nonempty null,
  input misalignment, count/address overflow, null/overflowing output ranges and
  output/input or output/output aliases. Place actual read-only allocations against both guard
  pages. Impossible-range negative inputs must reject before access; never
  fabricate a valid maximum-sized backing. Do not execute misaligned-result
  undefined behavior as if the current ABI promised a rejection.
- **Preservation:** observe unchanged input, allocation attempts and output
  sentinels. A test-only boundary observer can check pointer/count forwarding
  for selected calls. These observations do not prove universal absence of
  copies: unchanged input and zero allocations still permit stack copying.
- **Source refusals and tools:** reject wrong view kinds, unsupported loans,
  writable/consumed roots, extra roots and resource mixtures. Cover nominal
  shadowing, imports, check/API/context, both editors, stale provider/source
  revisions, invalid edits and export collisions. Refusal must not publish
  products or modify existing files.
- **Admitted counterexamples:** safely confuse element and byte counts, lose a
  subarray origin, bypass a returned-domain guard or reorder effects. Require
  actual Core admission and an independent behavioral difference. A tool error
  or native crash is not a semantic witness.

The behavior, Source, effect and later informed editor/mutation tapes are now
[frozen separately](../../surface/tests/libraries/word-spans/SOURCE.md). Receivers must
use explicit checked failures, including an optimized-Python false-pass control,
and retain source, tool and fixture pins. Runtime qualification must exercise
real Source → Core → Reference/native paths at O0/O2 and under sanitizers.
Distinguish two call requests from genuinely independent lowerings.

## Costs and adjacent work

Count complete clients, declarations, task-specific adapters, shared providers
and host setup for both Surface and direct Core. Measure authored source, unique
closure, cold/reused context and failure-inclusive agent work separately. Core
already borrows spans: capability parity is not a new Surface speed or size win.
Any future domain scan needs its startup work and code size counted explicitly.

The [existing vector comparison](../../surface/tests/collections/direct/README.md)
still costs 451 Surface tokens versus 377/376 for direct Core. This proposal
does not revise that loss or establish the minimum whole-agent 2× gate.

Coordinate with these existing owners and outcomes:

- [#73](https://github.com/vive-code-lang/vive/issues/73): Shahzad/Surface and
  Jeff/Core's remaining semantic histories, including future element validity
  and scoped-loan controls.
- [#74](https://github.com/vive-code-lang/vive/issues/74): ordering over host
  records, owned jointly with Core's host ABI work; raw word spans do not complete it.
- [#75](https://github.com/vive-code-lang/vive/issues/75): the separate mutable
  `ScopedTraversal.Plan` connector; no mutable traversal is admitted here.
- [#78](https://github.com/vive-code-lang/vive/issues/78): broader resource,
  cancellation, quiescence and real-adapter qualification remains separate.
- [#34](https://github.com/vive-code-lang/vive/issues/34): Jeff/Xatu's Core slice
  endpoints/search handoff, recorded as in review at intake. Preserve that scope;
  recheck its current status before depending on it.

## Order of work and open decisions

1. Review the full-range carrier scope and decide source identity, representation,
   exact formal shapes and outcome mapping. Production syntax stays open.
2. Freeze manual Core controls and independent behavior first. Continue the
   focused issue above and coordinate exact paths/spec ownership.
3. Measure existing Source refusals with fresh checked declarations and coherent
   Core tools; preserve byte and nominal controls.
4. Implement the bounded connector with essential regressions and paired-spec
   review. Qualify runtime, effects, physical boundary, tools and freshness.
5. Retain receipts and corruption checks, inspect readers, retire owned completed
   binaries and publish focused Conventional Commits with verified coordination.
6. Revisit semantic-domain spans only with an explicit scan/certification,
   stability and complete-cost decision. General records, collection loans and
   mutable traversal remain independent milestones.

The bounded development admission does not establish a native theorem,
performance result, production syntax or default object/numeric policy.
