# Reuse a checked forwarding contract

**Bounded implementation qualified at `0454add4`.** Static declarations derive
closed imported contracts; ordinary public functions keep explicit signatures.
See [S-MODULE-004](../../../spec/SPEC.md#s-module-004) for exact admission limits.

The sketch selects an imported public contract and binds a named scalar literal:

```text
module client1;
import policy;
pub run = policy.combine(success:0);
```

Its meaning is the equivalent explicit wrapper: retain the target's
unbound formal names/order and nominal types, pass zero in its `success` position,
and return its exact outcome contract. It creates no runtime closure. All
loaded bodies, public visibility, guards and graph revisions still matter.
The [frozen protocol](PROTOCOL.md) retains the pre-implementation proposal.

At counter revision `cef50d78`, both tokenizers give the same complete-source
counts. The 115-token policy is included in every candidate total; Core retains
the strongest qualified flat/modular/conditional-selection implementation.

| Clients | Best existing Surface | Forwarding sketch | Best Core | Sketch / Core |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 109 | 131 | 104 | 1.260 |
| 2 | 193 | 147 | 208 | 0.707 |
| 8 | 427 | 243 | 522 | 0.466 |

Keeping the original `as p` qualifier instead gives 133/151/259 candidate
tokens; its eight-client ratio is 0.496. Giving explicit wrappers the same
direct-import spelling produces 155/195/435 tokens, so shorter imports alone
do not explain the result. Sixteen existing-wrapper emission comparisons and
their API comparisons pass; those are not native executions of the sketch.
The [complete screen](../../../../docs/spec/results/surface-forwarding-screen.json)
retains exact source qualifications, files, counts and limits.

The eight-client source estimate justifies a bounded prototype. It does not
establish a language-wide 2x result, behavior, binary savings or whole-agent
efficiency. The one-client loss remains. The pre-implementation binding/API/refusal holdouts and eleven later asymmetric
peer cases now pass alongside the unchanged 192-case policy workload: 944
Reference and 2,832 native observations per compiler, both call strategies.
Fourteen source refusals and six admitted literal/position mutations pass too.
See [the execution record](../../../../docs/spec/results/surface-static-forwarding.json). Teaching, context, edit and repair
costs remain separate gates. Product composition stays an unimplemented option;
this experiment targets repetition in forwarding declarations.

## Qualified source and actual context costs

The [follow-up protocol](ACCOUNTING.md) and counter were frozen at `a495e95f`.
The [retained report](../../../../docs/spec/results/surface-static-forwarding-counts.json)
authenticates the executed source and every earlier control against its qualified
Git revision. Exact checked replies reconstruct the same source and resolved
context in a fresh directory; this is not another native run.

Both tokenizers reproduce the original complete-project counts. They also expose
the cost when each client retrieves its dependencies again, without a cache:

| Clients | Unique Surface / Core | Repeated cold Surface / Core | Cold ratio |
| ---: | ---: | ---: | ---: |
| 1 | 131 / 104 | 131 / 104 | 1.260 |
| 2 | 147 / 208 | 262 / 208 | 1.260 |
| 8 | 243 / 522 | 1,048 / 832 | 1.260 |

The eight-client **2.15x unique-source reduction is real for this workload**.
It does not survive repeated cold dependency retrieval against the strongest
Core treatment. Core receives the best control separately for each accounting
model; sharing is not reserved for Surface.
The cold penalty above belongs to the forwarding form. The existing flat Surface
control instead uses 109/218/872 cold tokens, versus Core's 104/208/832, a smaller
1.048 ratio. Both Surface forms remain available; a mixed-workload study must
retain the strongest applicable control on each side.

Actual eight-client direct-import exchanges show another overhead:

| Behavior context | cl100k tokens | o200k tokens |
| --- | ---: | ---: |
| Plain complete source plus revision | 1,608 | 1,608 |
| Structured reachable context | 3,048 | 3,104 |
| Checked source / automatic selection | 2,272 | 2,296 |

Automatic selection reduces the structured response, but remains **1.413/1.428x**
the plain-source control. Selected APIs cost 1,315/1,334 tokens and intentionally
omit behavior; that smaller response is not an equivalent answer to a behavior
question. These counts include exact requests, revisions and returned metadata.

The unique-source win has little room for common overhead: with an identical
extra cost `H` on both sides, `(243 + H) / (522 + H) <= 0.50` only when `H <= 36`.
This is a conditional sensitivity calculation, not a universal agent-cost bound;
teaching, reasoning and repair costs can differ and have not been measured.

The next screen should examine repeated dependency delivery and protocol overhead
before adding another format or cache. Give ordinary reads and Core equivalent
batching/reuse, count any new schemas or teaching, retain freshness/invalid-source
checks, and measure useful task success separately. No cache savings or minimum
whole-agent gate has been established. Continue beyond this visible source result.
