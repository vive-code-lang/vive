# Select a record payload while two leases are live

[The worker](score.vive) evaluates one arm of a match. If the selected
score refuses, both open files still close in reverse order. If a close
returns an ordinary error, a later error does not replace it.

Run the following commands from the repository root.

```sh
./vive check surface/tests/resources/record-payload-consumers/score.vive
python3 -m unittest surface.tests.component.test_record_payload_consumers
```

The component test uses the [shared provider](../compound-failure-scopes/provider.vive)
and [file observer](../stack-four/observer.c). It replays the
[16 original histories](CASES.json) with both expression and statement
matches. It checks results, output sentinels, the order of callbacks and
the final state of each lease. See the [original qualification](QUALIFIED.md)
for the earlier implementation.
