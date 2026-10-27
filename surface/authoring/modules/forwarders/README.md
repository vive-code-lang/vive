# Reuse a checked forwarding contract

**Source screen only: the proposed declaration is not implemented.** The
current frontend still requires an explicit public signature and function body.

The sketch selects an imported public contract and binds a named scalar literal:

```text
module client1;
import policy;
pub run = policy.combine(success:0);
```

Its proposed meaning is the existing explicit wrapper: retain the target's
unbound formal names/order and nominal types, pass zero in its `success` position,
and return its exact outcome contract. It creates no runtime closure. All
loaded bodies, public visibility, guards and graph revisions still matter.
See the [frozen protocol](PROTOCOL.md) before interpreting the sketch as syntax.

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
efficiency. The one-client loss remains. Freeze binding/API/refusal holdouts
before implementation, then run the unchanged 192 behavioral cases through both
actual lowering strategies and compilers. Teaching, context, edit and repair
costs remain separate gates. Product composition stays an unimplemented option;
this experiment targets repetition in forwarding declarations.
