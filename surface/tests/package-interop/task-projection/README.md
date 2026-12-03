# Mixed-package task split-exit projection control

This regression checks how two task workers call a Surface function whose logical result is a variant. In [the package](policy.vive), `choose(0)` returns `Other(0)` through the error exit declared in [the Core interface](api.vive). Each worker must reconstruct that constructor so its match can produce a value. Treating the exit as a task failure would prevent the parent from joining the two results.

| Inputs | Foreground result | Child result | Expected parent result |
| --- | --- | --- | --- |
| 1, 2 | 2 | 4 | `Ok(8)` |
| 0, 2 | 10 | 4 | `Ok(24)` |
| 1, 0 | 2 | 20 | `Ok(24)` |

The parent computes twice the foreground value plus the child value. The worker columns are derived from the source. The [runner](check.py) observes the parent through the package reference interpreter and the generated native pointer interface. Each must match the [manual expectations](CASES.json).

## Replay the three inputs

From the repository root after [building the developer tools](../../../BUILDING.md), run the focused check. In a Git checkout the runner reads the original fixture at `4c586d830`.

```sh
python3 surface/tests/package-interop/task-projection/check.py
```

The default run uses temporary output. For a qualification report, supply `--output PATH` with a new directory and clean tracked sources. The [investigation](STATUS.md) traces the original admission failure through the fix and links the [saved receipts](QUALIFIED.json). The “UNEXECUTED” field in the case file belongs to the original prediction made before the first run.
