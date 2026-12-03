# Operation source neighbors

Start with [rejections.json](rejections.json) when an operation changes which resources survive a call. Each pair admits a complete Core program, changes one use of a resource, and checks that the resulting program is rejected at the intended instruction. For example, [submission](submit.vive) must return the ready token and backing on refusal. After a successful transfer, using the old ready token violates custody. The [acknowledgement](ack.vive) and [retirement](retire.vive) cases cover duties that can outlive the backing. [Original thirteen pairs and diagnostics](../../../../docs/spec/results/surface-operation-source.json)

## Check Surface forwarding

Run from the repository root after `./dev build`. The [forwarding tests](../../component/test_operation_forwarding.py) exercise the public loader, import precedence and private declaration visibility. Then emit the [split completion client](../split/README.md#private-source-forwarding) and let Core check the resulting unit.

```sh
python3 -m unittest surface.tests.component.test_operation_forwarding
out=$(mktemp -d)
./surface/vive emit-core-unit surface/tests/operations/split/forwarding-candidate.vive \
  --entry finish --core-library core/bench/resource/owned-read/protocol.vive \
  --output "$out/completion.vive"
core/.lake/build/bin/vive check "$out/completion.vive"
```

The private forwarding binds the scalar `value` to zero. The provider returns the backing and a live acknowledgement duty on success. Refusal returns the original read. Both exits consume the receipt. Compare these places with the [independent role table](roles.json) before changing the projection. For the state after the call, follow [composition](../composition/README.md), [settlement](../settlement/README.md) or [retirement](../retire/README.md).

## Internal call plans

[check_plans.py](check_plans.py) compares the public Core declaration query with the role table. Distinguish the view's lexical root from its length and contents. Check entry occupancy and each exit separately, including unrelated duties that must survive the call. [check.py](check.py) exercises the positive and negative Core programs directly. Its `--core-tools-built-from` argument identifies the revision used to build the tools, and the runner checks the Core tree against that revision.

The [original guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/operations/source/README.md) records the first admission runs, draft failures and experiments with the Python operation planner. The [historical replay helper](../historical.py) restores an isolated checkout for runs that depend on that planner. The [reviewed source boundary](../../../../docs/research/operation-source-boundary.md) and [operation histories](../../../../docs/research/operation-contracts.md) explain the independent expectations for host events.
