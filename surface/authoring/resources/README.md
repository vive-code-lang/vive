# Resource source-cost diagnostic

The first explicit owner client is correct on its retained finite task, but it
does not yet justify the minimum 2x token target. Counting the full Surface
module and its required Core forwarding adapter gives **460 tokens**, compared
with **427 / 431** for the existing hand-written Core client (`cl100k_base` /
`o200k_base`). The ratio is **1.077 / 1.067**. Omitting the adapter would hide 132
required tokens. Generated Core is not an authored baseline.

| Counted source | cl100k_base | o200k_base |
| --- | ---: | ---: |
| Surface client, including domains and prototypes | 328 | 328 |
| Required Surface forwarding adapter | 132 | 132 |
| Hand-written Core client | 427 | 431 |
| Provider shared by both | 262 | 262 |

Including the shared provider once for each treatment gives 722 versus 689 / 693
tokens, ratios 1.048 / 1.042. No unlimited amortization or hidden prelude is
assumed. The complete source includes its comments and formatting.

This is a diagnostic of one visible development task, **not** a held-out authoring
study, an S3 gate or a general equivalence result. Both clients were actually
replayed against the unchanged thirteen-case oracle at O0/O2 and with sanitizers;
Surface uses both call strategies. The original Core control assumes the
bounded provider/input premise and lacks Surface's general boundary guards.
Their observable equivalence is qualified only for those cases. Do not inflate
the Core client with redundant checks to claim a better ratio, or mistake these
counts for whole-agent cost or a binary-size result.

[Counts and provenance](../../../docs/spec/results/surface-owner-source.json),
[Surface execution](../../../docs/spec/results/surface-owners.json) and the
[fresh hand-Core replay](../../../docs/spec/results/surface-owner-control.json)
remain separate evidence. `count.py` requires passing execution reports and
checks their native observations against the original literal oracle before
counting source with the pinned authoring tokenizer.

The result directs the next design work:

- Avoid a forwarding adapter solely to reconcile an opaque owner's parameter
  name. A unique checked nominal owner can potentially be mapped without new
  syntax; scalar input names and all custody facts must remain unambiguous.
- Move reusable domain/prototype contracts into an actual reusable Surface
  library boundary. Count cold setup and declared repeated-use workloads
  separately; imported contracts cannot become invisible setup cost.
- Evaluate compositional ordinary scope handling against the explicit client.
  Primary and finalizer errors must remain independently available, including
  zero, and ordinary failure must not turn into a trap.

None of these follow-ups is measured or implemented by this report. Keep the
explicit source and independent oracle as controls for future shorthand.

## Direct-owner follow-up

The checked unique-owner mapping removes the forwarding adapter. The new client
uses **329 tokens** on both tokenizers, a 28.5% reduction from the original 460
client-plus-adapter count. Its Surface/Core ratios are 0.770/0.763; the minimum 2x
target is still not met. Including the shared provider gives 591 versus 689/693
tokens, ratios 0.858/0.853. The finite-case and extra-boundary-guard caveats above
still apply. [Separate counts](../../../docs/spec/results/surface-owner-direct-source.json)
retain the original figures alongside the new direct-provider replay base.
No whole-agent, native-performance or binary-size improvement is inferred.

## Private policy-helper cost

The complete helper-based owner client uses **368 tokens** on both pinned
tokenizers, versus **329** for the direct explicit client: **11.9% more cold
source**. Both preserve the same thirteen-case oracle, including the helper trap
while an owner is live. The helper form is useful composition, but it is not a
token reduction for this single task. Against the hand-Core control its ratios
are 0.862/0.854, still above the required 0.50. Including the shared provider
gives 630 versus 689/693 tokens, with the original finite-case/guard caveats.

[Retained counts](../../../docs/spec/results/surface-owner-policy-source.json) include both helper bodies, declarations and the provider
cost. Repeated-use benefits and whole-agent cost remain unmeasured. Do not hide
helpers in a prelude or add them only to one treatment. The next authoring
experiment must remove repeated obligations through a checked reusable contract
or simpler source form, then count cold setup and declared reuse independently.


## Retained-input source accounting

`transitions.py --output /tmp/vive-transition-counts.json` compares the previous
and retained-input Surface clients after validating their recorded finite
behavior. Use the pinned research environment with tiktoken 0.12.0. Complete
source plus remaining wrapper is 896/898 tokens before and 912/917 after; both
encodings therefore show a small increase. The provider-inclusive totals and
limitations are in [the retained report](../../../docs/spec/results/surface-retained-source.json).
This is a comparison between two Surface clients, not the minimum 2x Core gate.

## Private retained-owner helper cost

The complete owner-helper source uses **415 tokens** on both pinned tokenizers,
versus 368 for the previous pure policy helpers and 329 for the direct client.
That is **26.1% more** than the direct form for this single task. Including the
common provider gives 677 versus 630 and 591. Nested composition preserves the
thirteen-case behavior but does not itself compress cold source. Every helper
body, contract and provider remains counted; reuse and whole-agent cost remain
unmeasured. The minimum 2x gate is still open.

Run `.venv/bin/python surface/authoring/resources/helpers.py --output /tmp/vive-helper-counts.json`.
The script validates retained independent observations before counting complete
source. It compares Surface forms only; it does not establish a Surface/Core
acceptance ratio or general equivalence.

[Count record](../../../docs/spec/results/surface-owner-helper-source.json).

## Two-owner source partition

The qualified two-owner fixture contains **629 / 619 client tokens** and a
**319 / 315-token shared provider** (cl100k / o200k). The client partitions are:

| Source responsibility | cl100k | o200k |
| --- | ---: | ---: |
| Domains, owner prototypes and closed report alternatives | 183 | 175 |
| Complete three-cause combiner | 188 | 187 |
| Retained edit helper | 31 | 30 |
| Entry control flow, including guard/loop cases | 227 | 227 |

This historical source screen covered one visible test fixture before an
independently qualified Core baseline existed. Its partition record establishes
no ratio or whole-agent gain; the later comparison is linked below. Provider
setup, agent context and repairs cannot disappear from later comparisons. [The record](../../../docs/spec/results/surface-nested-source-partitions.json)
comes from `partitions.py` with the pinned tokenizers; whole-client and segmented
counts are recorded separately.

The largest opportunities are repeated contracts and explicit Cartesian error
composition, not punctuation. Evaluate a reusable checked Surface contract
boundary and a closed labeled product of copyable outcomes. The latter could
retain independent presence tags and payloads without asking agents to spell all
eight combinations. It must preserve role identity when two causes share a type,
zero-valued failures, every payload guard and independent copies. Factored tags
must not require enumerating exponentially many alternatives during compilation.
These are candidates, not implemented types, syntax or performance results.

The later [qualified authoring comparison](nested/README.md) now supplies a
handwritten Core control and a simplified Surface treatment with the same
observed boundary guards and policy across all 42 literal cases. Do not use
generated Core as the cost baseline or add redundant checks merely to enlarge it. Compare cold
setup and declared repeated-use workloads separately. Retain the explicit
three-cause source and the parked scope sketches as controls. A reusable
combiner is not permission to choose retry, rollback or cancellation policy.


## Qualified two-owner authoring cost

The simplified client uses **524/515** tokens versus handwritten Core's
**770/776**. Ratios are **0.681/0.664**, or **0.774/0.761** including the shared
provider once per treatment. Both versions pass the frozen behavior oracle,
including guarded input/provider failures, zero-valued causes and exact cleanup.
The original compiler fixture remains a separate control at 629/619 tokens.

[Read the comparison and rerun commands](nested/README.md). The minimum 2x
source gate and whole-agent gate remain open. Relocating contracts alone cannot
reduce cold total source; evaluate declared repeated-use workloads separately.
A product-shaped report changes the public result unless a counted adapter
preserves the existing contract. Future syntax must retain that distinction.

The [staged schema writer](staged-schema/README.md) is a source-only maintenance
candidate for short writes, ordered flush and sync, and consuming close.
