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
