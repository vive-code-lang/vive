# From mathematical methods to Vive experiments

Research proposals, not implemented features, proven Vive properties, or a
claim of worldwide novelty. The contribution is the specific combination of
methods with Vive's typed places, exit-specific custody and agent authoring
constraints. General mechanisms have prior art. This extends rather than
replaces the [earlier proof research](../ai-assisted-verification.md).

## What to try first

| Work | Component | First decisive counterexample |
| --- | --- | --- |
| Keep just the facts that cross a control-flow cut | Core optional analysis | Separately possible facts cannot be joined when they come from incompatible predecessors. |
| Assert the origin of an outgoing resource, without adding a runtime test | Surface checking and diagnostics | Two same-type, same-layout owners come from different inputs; physical slot equality is not custody identity. |
| Give agents a complete, expandable refusal explanation | Surface editor/query and Core diagnostic projection | A shorter diagnostic recommends touching the wrong source binding or elides a live obligation on an edge. |
| Commit only the part of an operation justified at that time | Core optimizer and observation oracle | The final bytes match, but a write, publication or callback happened before the original refusal point. |
| Reuse evidence only when a checked footprint still matches | Core tooling, then Surface integration | Adding a better candidate for a previous lookup changes resolution without editing any previously selected declaration. |
| Widen computation without silently changing checked overflow | Surface library view of Core numeric kernels | Two individually representable operands sum outside the narrow range, then cancel into range. |

First run the cut and origin ideas as **read-only reports** on existing fixtures,
with a frozen small oracle. No runtime aid, target feature, language keyword,
new required proof, or changed default is needed to learn whether either works.

## 1. Exact frontier summaries at control-flow cuts

**Source and prior art.** [Parity lifts][parity] sections 1.1-1.2 reduce a
compatible finite-domain choice to a distinguishing test with bounded bags.
Its time exclusions are conditional on positive-rate ETH, not a model for the
compiler. [Bounded-treewidth embeddings][treewidth] section 2 uses consistent
bag laws and separators for undirected weighted metrics. Neither proves
anything about Vive. Existing program analysis already supplies
[trace partitioning][partition], and [Core optimizer replay][optimizer]
already reports per-edge guaranteed gaps. Reuse that report. The question
is whether a *correlation between a descriptor and a fact* is currently lost,
not whether per-edge proofs can be displayed at all.

**Candidate.** At a selected join, export an optional bounded table of live
correlations that cross that cut: e.g. predecessor edge, checked descriptor
identity, SSA extent/value and capacity comparison. Project unrelated locals.
If A admits `(view_a, len >= 8)` and B admits `(view_b, len >= 4)`, never reuse
`len >= 8` for `view_b`. First pilot: the existing decision to skip one later
bounds check inside a typed byte worker. Bind facts to actual SSA definitions
and readable on-edge places; call success/refusal can have different transfer
relations. Loops, open effects and unbounded disjunctions keep ordinary
analysis. Do not add a general graph matcher to decide equivalence.

Check each retained row against the admitted graph and require **coverage** of
every reachable predecessor. Exclude an edge only if the ordinary analysis
justifies that exclusion; proving one row can occur is not proof that others
cannot. Reuse the ordinary difference certificate where it already suffices.
Cap rows, bytes and work per join; on overflow, use the old conservative join,
not a partial summary. Required ownership and admission remain unchanged.
Test an edge reversal, a renewed descriptor reusing the same slot, and two
different SSA spellings with identity proven equal as a positive control.
Pin the current interval/difference plan and always-guarded execution before
the experiment. A wide chain/diamond exposes repeated expansion that a small
scalar kernel hides. If the corpus exposes no useful gap or the table growth
dominates, keep the report only.
**Contracts:** [Core VC-005][c5], [VC-016][c16], [VC-019][c19].

## 2. Explicit origin checks without more ownership syntax

**Source and prior art.** The [bounded-bag witness paper][parity] separates
local compatibility from global choices; the analogy is exact identities on
intersections, not graph equivalence. [Vive's existing checked origin study][origin]
already separates authored bindings, generated operations and final Binding
identity. [Scribble][scribble] illustrates projected protocol roles but is not a
solution to Vive's physical frame, effect prefix or terminal obligations.

**Candidate.** In an existing sum arm, the programmer or structured editor can
ask the checker to explain whether a particular returned payload, on that exact
exit, carries the duty transferred from an earlier argument. Use a read-only
origin query first. Only if an independently graded task routinely needs the
assertion, consider scoped source notation. For example, an intentionally
non-runnable grammar sketch:

```text
match deliver(take request) {
    Applied(receipt) => return publish(receipt);
    Refused(owner from request) => return recover(take owner);
    Unknown(pending) => return defer(take pending);
}
```

Here `Refused` names a returned Surface constructor on **Core success**,
not the connector's ordinary Core refusal continuation. On actual Core
refusal the private connector does not supply a payload to recover. `deliver`
and this pattern spelling are sketches, not admitted test fixtures.

`from request` would be a static, non-binding assertion about the checked
producer role at the call, not a second read of the moved variable, a runtime
test, recovery policy, alias grant or permission to drop `pending`. Compare
the plain arm, a structured origin query on the two authored spans, and a
call-relative variant `from formal(req)` where `req` names the producer formal,
not a variable resolved inside the arm. All variants need the same checked
call site, taking actual, formal, exact Core exit, returned constructor and
payload. Identical type, slot and finalizer are insufficient: the same duty
must reach that payload on each represented path. No proof means `unsupported`,
not an assertion that supplies a missing premise. A public assertion that
needs a new provider promise would be a different cross-owner interface.
Keep the first pilot within an existing private admission connector.

Freeze negatives: swap equal-layout A/B origins, shadow the input name, consume
the duty on refusal, return a newly created owner of the same type, and return
the same physical slot under a split source move. Also retain an ordinary error
with code zero, acquisition failure before transfer, nested later-argument trap,
and `Unknown(pending)` that cannot be recovered by blindly retrying. Compare
Surface diagnosis, modeled custody and independently observed native events
separately. If exact origin is already adequately exposed, or this spelling
merely increases repeated annotations, stick to the query. **Contracts:**
[Surface VC-003][s3], [VC-004][s4], [VC-018][s18].

## 3. An expandable refusal diagnostic, with a completeness check

**Source and prior art.** [Cogentic sample compression][compression] is a
statement about realizable binary learning, not evidence that any selected
compiler examples generalize. [Cogentic orchestration][cogentic] retains a
ledger of accepted intermediate results and records of failed attempts. [Type
constrained generation][typegen] addresses syntax/typing, not intent. Vive
already has [bounded context, editor revision checks and honest unsupported
results][editor]. Its [repair study][repair] is a negative control: shorter final
source coincided with higher aggregate provider-token cost in that cohort.

**Candidate.** Pick one diagnosis: wrong held owner on a refusal edge. Return a
compact structured explanation containing the rule ID, first conflicting
authored use, expected formal, conflicting transition, exact ordinary
exit/synthetic cleanup role and a revision-bound expansion address. Use checked
identities, not raw name hashing or AI-generated diagnoses. Expansion must
reuse the same provider selection and visibility, or require a fresh query.
Compare the decision, use and edge against an independently authored full-path
oracle, not the long rendering of the same diagnostic. Completeness concerns
the selected rejection, not all possible repairs, and must state bounded or
unsupported analysis. Inspection never writes or decides which edit to apply.

Compare three distinct knobs: compact causal projection vs current reply for
identical source; structured body edit vs plain text for identical information;
only then `?`, refutable local, explicit `match` or a proposed assertion at fixed
feedback. Freeze tasks for zero error, equal nominal type/different finalizer,
shadowing, provider changes with unchanged visible source, and unsupported
analysis. Pay for expansion, teaching, schema, retries, last failing attempts and
no-result tasks; report independent success, full-task cost, source size,
latency and peak reply/CPU. A small response that points to a healthy later
`finish(a)` fails. Require the [existing 2x gates][tokens]: separate median
source and complete-task ratios, plus failure-inclusive tokens per accepted
task. Keep the established-language comparison separate.
**Contracts:** [Surface VC-012][s12], [VC-018][s18], [VC-019][s19].

## 4. An ordered observable prefix, not just equal final bytes

**Source and prior art.** [Incompressible Box Transport][box] separates correct
transition endpoints from an all-time observation guard and revises details
between manuscript editions. Its exact forced-flow model does not imply a
robust finite-precision simulation or a general Navier-Stokes result. Compiler
prior art includes [Alive2][alive] and [checked equality saturation][eqsat];
neither imports Vive's resource/lifecycle semantics. The previous Vive plan's
[scatter discriminator](../ai-assisted-verification.md#p1---certify-one-existing-core-optimization-boundary)
is the control, not a proposed wholesale trace semantics.

**Candidate.** For one grouped record worker, store a bounded observation
sequence at authorization/commit points: ordinary exit, output/sentinel
publication, first uncommitted row and relevant byte-store/order events. Use
this as a separate differential oracle and, only once justified, as a relation
for the current optimizer plan. It does not require instruction-by-instruction
trace equality or permanent logging. On the 7-byte destination case, the first
call's 8-byte preflight must refuse with no writes; on an 8-byte later refusal,
the prior big-endian field is already written. An internal reordering may be
legal when its difference is unobservable; moving a write past an admitted
callback or a refusal fence is not.

Include duplicate-and-restore (equal final bytes, wrong visible events), grouped
refusal inside a row, early refusal with ownership still live, and alternative
provider from the same carrier layout. Fix the observer and ordered trace before
comparing Reference, scalar C and optimized C. Proof is first about the selected
Core model; host events still need matched native evidence with exact producer
and flags. Invalidate an observation scope that misses a relevant effect rather
than broadening the theorem after seeing a false positive. **Contracts:**
[Core VC-003][c3], [VC-013][c13], [VC-016][c16].

## 5. Evidence reuse keyed on what a decision actually depended on

**Source and prior art.** OpenAI's [correction history][history] preserves a
faulty shared lemma, its affected downstream manuscripts and repaired editions.
Vive's [qualification footprints][footprint] already proposes command-scoped
installation inputs, and [Salsa][salsa] tracks dynamic query dependencies.
The narrower experiment is an **optional proof or diagnostic receipt** within
that policy, not another global build cache or a substitute for general semantic
versioning.

**Candidate.** Alongside proof identity and allowed axioms, record positive and
negative dependencies for one deterministic query: selected entity, absence of
an alternative declaration or viable overload, lookup scope, exit mapping and
selected profile. Use a canonical, closed encoder for these recorded facts and
ordinary re-evaluation when closure cannot be established. Do not treat a
public API hash as sufficient for optional body-dependent facts. A current
cache hit may reuse a proof only if it revalidates the new premises; the receipt
continues to identify the producing revision, not pretend to have been rebuilt.

To revalidate an absent competitor, rerun the relevant scoped lookup or use a
versioned lookup index whose complete candidate universe was checked. Testing
that the old selected name is still present cannot check absence. Compare the
warm result with a cold query on the same new input, including refusal.

Compare full revision repinning, always recompute, and explicit footprint
replay. Add a shadowing declaration, change profile selection, change a callee's
private refusal behavior, and retarget equal-byte imports to new identities.
A counterexample missed by membership or order checking disqualifies narrow
reuse. Begin with deterministic procedures only; opaque compiler plugins,
undeclared host effects, code generated from environment and packages without
closed dependencies remain on conservative rules. **Contracts:** [Core VC-019][c19],
[Surface VC-019][s19], [VC-020][s20].

## 6. Exact arithmetic at a boundary without implicit widening

**Source and prior art.** The [exact sampling paper][sampling] separates
bounded-time approximate sampling from exact output-law correction with
expected, not worst-case, cost. This is an analogy, not evidence about a
single numeric result. The [OpenAI LP paper][lp] separates exact certificates
from search; [Shewchuk's adaptive predicates][shewchuk] supply prior art for
filter-plus-exact checks. None shows a speed gain for a Vive word kernel.

**Candidate.** Test a library-visible pair returning the full product for a
bounded word before an explicit destination check. Compare the existing
[Core `word_product` library][word-product] for the **unsigned** two-word
full product. Use the matching checked narrow and widened unsigned kernels
for that comparison; a separate signed fixture checks trapping semantics.
Compare intermediate observations, not just final bits. A signed
cancellation case `(x+3)-3` in `Small` can trap at `x+3`; exact arithmetic
followed by one narrowing check would change that outcome. If a library chooses
mathematical wide intermediates, require that choice at a named boundary and
preserve trap/refusal distinction; do not infer it from assignment type or
profitable register widths. Compare unsigned `0` and `MAX * MAX`, a separate
signed minimum case, aliasing/publication, cold build and complete artifact
roots. Opt-in numerical controls come before any `wide` keyword or implied
big-integer allocation. **Contracts:** [Core VC-001][c1], [VC-013][c13],
[Surface VC-001][s1].

## Advancement

Start with one private, acyclic producer/use example for each owner. For
Core, start from a retained typed access reported by `opt inspect`, then
freeze unchanged guarded execution and concrete edge-specific byte
observations. For Surface, start from the [checked origin study][origin] and a
single supported private producer, with a deliberately swapped same-layout
owner as the first holdout. Expose only read-only evidence. Stop at any false
accept, lost ordinary refusal, wrong lineage or hidden cost.

Use [G0-G6][gates], the [paired edition workflow][specs] and the [microbenchmark
policy][bench] before promotion. Surface `VC-003`/`VC-004` own the assertion
and custody rules if syntax later wins; `VC-018` owns diagnostics. Core
`VC-016` owns preservation, and `VC-019` owns bounded planning and ordinary
fallback. Stage changes and conformance evidence separately. Do not change
defaults, introduce a proof runtime, use a reviewer as an authority, or infer
DefraDB parity from these candidates.

[parity]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Parity-lifts-and-bounded-treewidth-witnesses-for-Weisfeiler-Leman-equivalence-September-25-2026/paper.pdf
[treewidth]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/L1-Embeddings-of-Graphs-of-Bounded-Treewidth-September-23-2026/paper.pdf
[partition]: https://www.di.ens.fr/~mauborgn/publi/esop05.pdf
[optimizer]: ../../../core/tools/optimizer.md
[origin]: ../authored-origin-correspondence.md
[scribble]: http://mrg.doc.ic.ac.uk/publications/scribbling-interactions-with-a-formal-foundation/Scribble10.pdf
[compression]: https://raw.githubusercontent.com/google-research/google-research/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/vc_sample_compression/Near_Quadratic_Sample_Compression.pdf
[cogentic]: https://arxiv.org/abs/2609.40324
[typegen]: https://arxiv.org/abs/2504.09246
[editor]: ../../../surface/EDITING.md
[repair]: ../../../surface/authoring/agent-pilot/repairs/README.md
[box]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Incompressible-Box-Transport-and-Finite-Computation-October-6-2026/manuscript.pdf
[alive]: https://users.cs.utah.edu/~regehr/alive2-pldi21.pdf
[eqsat]: https://www.isa-afp.org/entries/Equality_Saturation_Checker.html
[history]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/history.md
[footprint]: ../qualification-footprints.md
[salsa]: https://salsa-rs.github.io/salsa/overview.html
[sampling]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exact-Uniform-Sampling-of-Contingency-Tables-with-Arbitrary-Margins-September-24-2026/main.pdf
[lp]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf
[shewchuk]: https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf
[word-product]: ../../../core/std/word_product.vive
[tokens]: ../../../surface/TOKENS.md
[gates]: ../../vive/17-first-principles.md#a-falsifiable-next-implementation-plan
[specs]: ../../spec/README.md#a-change-to-either-language
[bench]: ../../../benchmarks/POLICY.md
[c1]: ../../../core/spec/SPEC.md#vc-001
[c3]: ../../../core/spec/SPEC.md#vc-003
[c5]: ../../../core/spec/SPEC.md#vc-005
[c13]: ../../../core/spec/SPEC.md#vc-013
[c16]: ../../../core/spec/SPEC.md#vc-016
[c19]: ../../../core/spec/SPEC.md#vc-019
[s1]: ../../../surface/spec/SPEC.md#vc-001
[s3]: ../../../surface/spec/SPEC.md#vc-003
[s4]: ../../../surface/spec/SPEC.md#vc-004
[s12]: ../../../surface/spec/SPEC.md#vc-012
[s18]: ../../../surface/spec/SPEC.md#vc-018
[s19]: ../../../surface/spec/SPEC.md#vc-019
[s20]: ../../../surface/spec/SPEC.md#vc-020
