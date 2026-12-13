# Operation source neighbors

Start with [rejections.json](rejections.json) when an operation changes which resources survive a call. Each pair admits a complete Core program, changes one use of a resource, and checks that the resulting program is rejected at the intended instruction. For example, [submission](submit.vive) must return the ready token and backing on refusal. After a successful transfer, using the old ready token violates custody. The [acknowledgement](ack.vive) and [retirement](retire.vive) cases cover duties that can outlive the backing. [Original thirteen pairs and diagnostics](../../../../docs/spec/results/surface-operation-source.json)

## Check Surface forwarding

The [private typed client](forward.vive) forwards all eleven operations in the
[role table](roles.json). For example, `target_first` takes a pending read and
a target receipt. It passes `value: 0` to the provider. Success returns the
buffer and a late acknowledgement duty. Failure returns the original read.
Both exits consume the receipt. Follow the [four-handler client](../whole_read/lexical/README.md)
to see how the caller settles the remaining duties.

From the repository root, build the [Core tools](../../../../core/README.md),
including `declarations`, and run the [forwarding tests](../../component/test_operation_forwarding.py).

```sh
python3 -m unittest surface.tests.component.test_operation_forwarding
./vive context surface/tests/operations/source/forward.vive --entry target_first
```

The tests compare the checked provider's live inputs and both exits with the
independent table. They compare the caller's physical slots, types and anchors
with the provider's after removing the literal operands. The editor shows the
caller's logical results. The private functions have no public host entry.
Selecting or tabulating saved declaration metadata grants no right to call a
procedure or to dispose of its resources.

## Check Core misuse cases

[check.py](check.py) runs the 13 admission and refusal pairs. Build the Core
tools at the revision passed to `--core-tools-built-from` and choose a new
directory for the inputs and report.

```sh
python3 surface/tests/operations/source/check.py --artifacts /tmp/read-neighbors --core-tools-built-from HEAD
```

The [original guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/operations/source/README.md) records the first admission runs, draft failures and experiments with the Python operation planner. The [historical replay helper](../historical.py) restores an isolated checkout for runs that depend on that planner. The [reviewed source boundary](../../../../docs/research/operation-source-boundary.md) and [operation histories](../../../../docs/research/operation-contracts.md) explain the independent expectations for host events.
