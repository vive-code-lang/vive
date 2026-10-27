# Checked interface expectations

These fixtures freeze semantic expectations before the Surface query adapter is implemented. [`facts.json`](facts.json) is an independent assertion format, not a competing Core API schema. The Core team owns the checked query and module visibility. Surface must preserve its result rather than reconstruct ownership analysis.

`client.vive` imports two modules with same-named private helpers. Its public projection must keep the seven visible procedures in Core loader order while hiding both helpers: entry module first, then imports depth first at their first visit, with textual declaration order within each module. `Secret` appears in public signatures as a module-private nominal record; `Ticket` is a module-private resource representation. Their identities remain usable, but their fields are not exposed to this importing client. The `secret_field` result is borrowed from `data`; that declared source must survive serialization rather than being flattened to a word.

`consume` vacates its ticket on both normal outcomes and produces an error word only on error. `try_consume` returns its ticket on refusal. The difference must survive querying; neither signature states a cancellation or trap-cleanup policy. `invalid.vive` deliberately abandons an acquired ticket. The query must reject that program before returning a usable declaration summary.

The positive client currently admits nine typed procedures, including the two private helpers. The invalid program rejects because `ticket` must be vacant. Those are source-admission checks, not a passing query or Surface implementation. The earlier [cursor facts](../resources/interface-facts.json) provide a separate existing-library control with private foreign leaves and no host grant from metadata access.

```sh
core/.lake/build/bin/vive check surface/tests/interfaces/client.vive
# Expected rejection:
core/.lake/build/bin/vive check surface/tests/interfaces/invalid.vive
```

After the Core query lands, compare actual normalized observations to these literals, including private-field omission, exact slot order and loan source. Retain the query version and source context, and reject unsupported shapes before any later lowering. Query-only success does not establish a generated resource connector.

## Recorded order correction

The original freeze at `bfe19d5` placed provider/imported procedures before the client. Core's existing loader uses entry-first order. The Core director selected that established order for the query, including shared/cyclic imports; the implementation and paired draft.17 document it. `facts.json` retains the original order and correction provenance separately. Only this cross-module enumeration expectation changed; the 13 formal tuples, three occupancy bits per formal, returned loan, opaque types and rejection expectations are unchanged. An adapter replay must compare actual order, not sort both sides to conceal the discrepancy.
