# Mixed-package task split-exit projection control

Both task workers call [`choose`](policy.vive). A zero input makes `route`
refuse with payload zero. `choose` uses `match try` to turn that exit
into `Other(0)` and a successful exit into `First(x)`. The workers
match these ordinary values before the parent joins them. A task launch
failure has its own `Err(0)` result.

The [interface](api.vive) publishes the typed `run` result. The `words`
adapter keeps the original two output pointers for C callers.

| Inputs | Foreground result | Child result | Expected parent result |
| --- | --- | --- | --- |
| 1, 2 | 2 | 4 | `Ok(8)` |
| 0, 2 | 10 | 4 | `Ok(24)` |
| 1, 0 | 2 | 20 | `Ok(24)` |

The parent computes twice the foreground value plus the child value. The worker columns are derived from the source. The [runner](check.py) observes the parent through the package reference interpreter and the generated native pointer interface. Each must match the [manual expectations](CASES.json).

## Replay the three inputs

From the repository root after [building the developer tools](../../../BUILDING.md), run the focused check.

```sh
python3 surface/tests/package-interop/task-projection/check.py
```

The default run uses temporary output. For a qualification report, supply `--output PATH` with a new directory and clean tracked sources. Qualification records the current revision and checks the original predictions at `4c586d830` and the typed package at `ecb446269d`. The [investigation](STATUS.md) traces the original admission failure through the fix and links the [saved receipts](QUALIFIED.json). The “UNEXECUTED” field in the case file belongs to the original prediction made before the first run.
