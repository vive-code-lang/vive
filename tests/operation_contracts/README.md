# Independent operation-contract fixtures

Read the [cross-layer profile](../../docs/research/operation-contracts.md).
`histories.json` freezes literal observations before a new transition model or
Surface adapter. It does not reuse generated Core or native results as its oracle.
The existing Core owned-read fixture remains a separate prerequisite with its
own source, generation range and evidence.

Shape references factor repeated expectations. Every history fixes its initial
generation, event arguments, accepted/rejected decision, complete custody/access
shape, contents and result count. A shutdown prefix ends unresolved; only an
explicitly separate drain trace advances it. No backend execution is claimed.

Next: an independent model with positive reachability and counterexample-producing
policy mutations, then a reviewed Surface/Core profile and actual adapter replay.
