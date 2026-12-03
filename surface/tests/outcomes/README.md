# Tagged result boundary control

This handwritten Core fixture isolates the two-output calling convention used by the first Surface `Result` experiment. Use it to diagnose a disagreement at the host boundary. For the complete path from Surface source, use the generated Result cases. [Core fixture](tagged.vive) · [Surface cases](../results/README.md)

| Input word | Native return | Published tag and payload |
| --- | --- | --- |
| 0 | true | `1, 7` (ordinary error) |
| 1 through 10 | true | `0, input` (success) |
| 11 or larger | false | Both output pointers retain their sentinels |

The Lean observer reads the two named outputs with `runHostObserved`. The C caller provides separate aligned, writable pointers. The last row exercises the fixture's private Core `err` path. The mutation flips the tag while preserving the payload so that the caller can detect a wrong alternative. [Reference observer](Reference.lean) · [C caller](adapter.c)

From the repository root, run `./dev build` with the pinned Core toolchain. Put its `lake` on your path and use a C compiler with address and undefined-behavior sanitizers.

```sh
work=$(mktemp -d)
python3 surface/tests/outcomes/replay.py --lake lake --cc gcc \
  --artifacts "$work/outcomes" --report "$work/report.json"
```

The replay checks 16 Reference cases and 48 native observations across O0, O2 and the sanitized build. The report also records whether the wrong-tag mutation was detected. [Retained Clang and GCC observations](../../../docs/spec/results/surface-outcomes.json)
