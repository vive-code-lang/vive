# Duty-free scalar helpers in resource graphs

A whole checked scalar helper can contain a value-producing match while its
ordinary caller holds a resource. Admission derives a pure scalar/Result call
closure and checks empty custody through the helper's scrutinee and every arm.
The caller keeps its existing failure/cleanup continuation. A direct expression
join over live duties remains excluded. Read the [architecture](ARCHITECTURE.md).

## Observed gates

| Gate | Source / compiled tools | Actual outcome |
| --- | --- | --- |
| Baseline | `444a77a2cbff28e4b1fd0329b8d2f01c0ef9c458` / `e0d146031649498b3466bc6f8e04d51ea9418a5f` | Nine expected statuses: eight exit 0; candidate exit 2/S_UNSUPPORTED |
| All-five build | `8f85ea5eaff70d2e1c3b7960fd43f5df2d6a07bb` / same | Exit 0; 78.670562 s |
| Explicit unchecked/mapping-only check | Same source/tools | Exit 0; 0.969260 s; all three unsupported contexts reject |
| Corrected focused checks | `a212f2181db286234208ea3fb2079896e36f15bb` / `8f85ea5eaff70d2e1c3b7960fd43f5df2d6a07bb` | Exit 0; 63 methods, 2.350 s unittest / 2.473971 s supervisor |
| Resource-caller runtime | `a1211442e3d95c3e154b6e4c3b4716e4bc29f373` / same compiled tools | Exit 0; 47 commands all 0; 8 Reference / 16 native observations |
| Separate closed-template composition | `4f604408c2eb39ed7db9a7a4596364af600c75ae` / same compiled tools | Exit 0; one method, 0.232 s unittest / 0.317405 s supervisor; Source/API and both checked Core modes only |

The five-file packet is frozen at `444a77a2c`, and ten additional valid-control
fence pairs at `350c43545`, before new target observations. Runtime compares the
ordinary statement-match helper control and expression-match candidate, inline
and shared calls, and native O0/O2. Two independent histories cover successful
publication and a helper guard trap after the caller acquired its resource.
Reference reports no held element on either history. Native checks full Result
tag/payload words, raw refusal sentinels `987654321` / `123456789` and three
canaries. Actual producer/finalizer targets, physical masks and before/after
provider snapshots remain unchanged.

The exact reused provider represents a nominal resource as a pure word handle.
It does not measure physical resource allocation or C finalizer events. Neither
held-zero nor output behavior establishes a native finalizer count/order. All
eight owned ELFs are removed and absence-checked: 125,536 logical / 131,072
allocated bytes recovered. No owned Cargo output was created.

## Preserved prerequisite failures

The first focused run at `8f85ea5ea` exits 1: the external-provider control used
`gate` where the actual provider names its input `x`. The first correction at
`a48e35696` also exits 1: a nonsingleton error contract requested a word the
provider does not publish. Neither failure earns purity-boundary coverage.
[FENCE-CORRECTIONS](FENCE-CORRECTIONS.json) preserves both observations and
applies the exact `x` formal plus supported singleton `Tiny` error contract to
both treatments. Original frozen fixture bytes remain unchanged. All corrected
controls admit before the intended refusals are tested.

The historical combined resource-graph refusal is adopted explicitly in
[ADOPTION](ADOPTION.json); only its independent pure helper gains permission.
It was not an isolated live-owner check. New controls retain direct live-owner,
owner-producing-function, hidden acquire/provider, unused owner parameter,
nominal/constant/scope/tag/arity and unchecked-context boundaries. The additional
closed numeric instance has Source/Core evidence only; it adds no runtime credit.

The earlier full 2,946-method pass remains at `5b8a7974d` / tools `e0d146031`,
before this change. No new full, native theorem, owner-return ABI, emitter duty
join, performance or whole-agent efficiency result is claimed.

The [combined evidence summary](../../../../docs/research/results/independent-scalar-match-linux-20261118.json)
records immutable upload, fresh download, all-member checks, standard isolated
restore and optimized saved-reader verification, each exit 0. Nine members
retain 281,347 payload bytes, 153 raw captures, 93 selected exact Git objects
and notices. Retention-preparation selector/indentation failures are preserved
separately from language-test results. Prefix normalization is disclosed and
original receipts remain unchanged. Restore with
`python3 scripts/artifacts.py restore independent-scalar-match-linux-20261118 --from release`.
