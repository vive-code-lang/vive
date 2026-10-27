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
