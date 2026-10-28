# Checked interface expectations

These fixtures froze semantic expectations before the Surface query adapter was implemented. [`facts.json`](facts.json) is an independent assertion format, not a competing Core API schema. The Core team owns the checked query and module visibility. Surface must preserve its result rather than reconstruct ownership analysis.

`client.vive` imports two modules with same-named private helpers. Its public projection must keep the seven visible procedures in Core loader order while hiding both helpers: entry module first, then imports depth first at their first visit, with textual declaration order within each module. `Secret` appears in public signatures as a module-private nominal record; `Ticket` is a module-private resource representation. Their identities remain usable, but their fields are not exposed to this importing client. The `secret_field` result is borrowed from `data`; that declared source must survive serialization rather than being flattened to a word.

`consume` vacates its ticket on both normal outcomes and produces an error word only on error. `try_consume` returns its ticket on refusal. The difference must survive querying; neither signature states a cancellation or trap-cleanup policy. `invalid.vive` deliberately abandons an acquired ticket. The query must reject that program before returning a usable declaration summary.

The public `./surface/vive core-api` adapter now passes the independent comparisons in both public and lexical views. The positive client admits nine typed procedures, of which seven are visible to the importing client. The invalid program rejects because `ticket` must be vacant and emits no query JSON. A separate declaring-module view exposes its own private helper and readable fields; the imported cursor view hides its private foreign leaves. The earlier [cursor facts](../resources/interface-facts.json) provide a separate existing-library control with private foreign leaves and no host grant from metadata access.

```sh
core/.lake/build/bin/vive check surface/tests/interfaces/client.vive
# Expected rejection:
core/.lake/build/bin/vive check surface/tests/interfaces/invalid.vive
```

`replay.py` compares actual observations to these literals without sorting away declaration order. Four corruptions of observed data are detected: changed procedure order, lost refusal custody, lost loan source and exposed private fields. Two later holdouts remain separate from the original freeze: a plain record containing a resource still rejects implicit disposal, and editing a checked provider changes the reported error-exit occupancy. These are query checks, not native execution or generated cleanup.

## Recorded order correction

The original freeze at `bfe19d5` placed provider/imported procedures before the client. Core's existing loader uses entry-first order. The Core director selected that established order for the query, including shared/cyclic imports; the implementation and paired draft.17 document it. `facts.json` retains the original order and correction provenance separately. Only this cross-module enumeration expectation changed; the 13 formal tuples, three occupancy bits per formal, returned loan, opaque types and rejection expectations are unchanged. An adapter replay must compare actual order, not sort both sides to conceal the discrepancy.

## Query adapter

The default uses interpreted declarations. `--core-query compiled` opts into a
faster repeated query with a larger first build and executable; see the
[measured tradeoff](../../authoring/declaration-query/README.md). Both refresh
dependencies on each call under the same lock. The replay below accepts the
same option, preserving its independent declaration and rejection expectations.

```sh
./surface/vive core-api surface/tests/interfaces/client.vive --lake /path/to/pinned/lake
./surface/vive core-api surface/tests/interfaces/provider.vive --within --lake /path/to/pinned/lake
./surface/vive core-api surface/tests/interfaces/client.vive --core-query compiled --lake /path/to/pinned/lake
python3 surface/tests/interfaces/replay.py --lake /path/to/pinned/lake --artifacts /tmp/surface-query --report /tmp/surface-query.json
```

Build `Vive.Values.Declarations` with Core's pinned Lake first. `LAKE` or a `lake` on PATH may supply the tool when `--lake` is omitted. The adapter runs Core's public query and preserves its JSON fields, nested types and list order. Core owns checking and visibility. A malformed envelope, tool failure or invalid linked program publishes no usable summary. Query inspection can display Core types not yet supported by Surface lowering; this does not authorize importing those values. Host grants, finalizer selection, source-snapshot consistency and generated resource cleanup remain separate.

The [query evidence](../../../docs/spec/results/surface-query.json) records the actual projection observations, rejection controls and later holdouts.

## Selected declarations

Repeat `--select NAME` to retrieve the required checked procedures and their
transitive nominal dependencies in ordinary JSON:

```sh
./surface/vive core-api core/bench/resource/owned-read/protocol.vive \
  --select target_first --select late_ack --core-query compiled \
  --lake /path/to/pinned/lake
```

Selection follows a fresh full query and preserves provider declaration order,
every selected field, exact anchors and both exit masks. It reduces returned
context, not Core checking work. Dependent types remain opaque or readable exactly
as in that query; `--within` retains its existing lexical scope. Missing or hidden
names, duplicates and incomplete nominal dependencies fail without usable JSON.
Unknown metadata survives, including nominal references in retained envelope
facts. The default full query is unchanged; other commands reject `--select`.

The independently frozen `selection.json` covers privacy, refusal custody,
returned loans and order. `selection.py` runs the actual CLI with both query
engines, then edits an imported provider while preserving the entry source:
the selected refusal contract must change, and a later invalid provider must
fail instead of returning stale facts. Unit controls additionally cover cyclic
type dependencies, missing/ambiguous declarations and unknown metadata.

```sh
.venv/bin/python surface/tests/interfaces/selection.py \
  --lake /path/to/pinned/lake --artifacts /tmp/vive-query-selection
```

Review of both specs' VC-012/013 confirms no change to language admission,
visibility or host authority. The selector displays existing checked declarations,
including types unsupported by Surface lowering. It supplies no behavior summary,
disposal policy, atomic source snapshot or proof of application intent. The
[offline cost study](../../authoring/operations/CONTEXT.md) remains separately
pinned; this tooling change does not establish whole-agent token savings.
