# An anchored duty across a root read

This record describes pre-1.0 experiments. See the [typed settlement client and replay](../../README.md) for current instructions.

The independent client retains `Settled@slot` while a public test helper reads
the slice length. That helper neither receives the duty nor constructs a new
one. The caller drops the returned word, then performs the original recycle and
close sequence. The unchanged settlement receiver supplies all expected words,
allocation counts and policy mutations.

This follows Core's existing LateAck/private-decoder example without granting
Surface the decoder's private issuer authority. The helper lives only in the
test provider copy. It cannot mutate backing, settle an obligation or establish
physical event quiescence.

The signature-edit holdout will add an output word on both ordinary exits.
A fresh query must expose it; the old actual map must fail, and adding the actual
without accounting for the live result must also fail. A deliberately repaired
caller binds and drops that word. A subsequent invalid provider must fail its
query. A renamed-formal control retains explicit binding by provider role rather
than coincidental local spelling. Expected outcomes were frozen in `cases.json`
before the new harness.

At clean source/tools `a31d4e70`, the hand-Core and generated clients each pass
six Reference/36 native observations and 12/12 policy observations, with the
same complete outputs and allocation behavior. The [control](../../../../../../docs/spec/results/surface-operation-ambient-control.json)
and [plan record](../../../../../../docs/spec/results/surface-operation-ambient-plan.json)
retain their separate executions. The [provider-edit record](../../../../../../docs/spec/results/surface-operation-provider-edits.json)
contains 16 actual query/Core-check receipts and four plan refusals across both
query engines. Old emitted code also rejects against the added provider result;
renamed formals admit only with the corresponding explicit binding repair.

Core review identified a further combination: mandatory ambient custody across
a genuinely refusing helper in another module. The separately frozen case at
`155390e5` changes only the helper's return edge. Source/tools `4fcc971f` repeat
all six/36 and 12/12 observations for both callers. The [hand control](../../../../../../docs/spec/results/surface-operation-ambient-refusal-direct.json)
and [generated plan](../../../../../../docs/spec/results/surface-operation-ambient-refusal-plan.json)
remain separate from the ordinary-success profile. Run `control.py --ambient`,
adding `--planned` and/or `--ambient-refusal`; use `edits.py` for query freshness.

After Core's Reference primitive extraction, the ambient and generation plans
were actually replayed at `33f3be0a` with identical receipts apart from source/tool
pins. The [lossless record](../../../../../../docs/spec/results/surface-operation-reference-extraction.json)
preserves that result. Additional private foreign-adapter source checks were
reproduced locally from Core review, but are not native runs or a Surface grant.

These finite results support the next source experiment. They do not establish
arbitrary view mutation, physical event completion or a general compiler proof.
