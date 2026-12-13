# Independent return diagnostics

The [typed replay](../../component/test_diagnostic_islands.py) runs on
the current Surface compiler. From the repository root, build with
`(cd core && lake build surfaceCompiler)`, then run

```sh
python3 -B -m unittest surface.tests.component.test_diagnostic_islands
```

The test uses the parser’s declaration sites to omit unselected
single-line functions in memory. Both domains and all original line
numbers remain in place. It compares full and isolated checks, repairs
the two errors in either order and reads the signatures during failed
edits. It leaves the editor and ordinary whole-module checker unchanged.

## One local scalar call

The caller and its actual callee stay together. With a broken callee,
the checker reports the leaf’s error. After repair, it can locate an
invalid argument in the caller. A successful isolated check says nothing
about the omitted functions.

## Reuse one parsed module

The former scalar observer and snapshot adapter used a retired frontend.
Their [original implementation and inputs](https://github.com/vive-code-lang/vive/tree/70c9b228d8689c766ae95fb03bb019c9b1b6aeae/surface/tests/editing/diagnostic-islands)
and [observer](https://github.com/vive-code-lang/vive/blob/70c9b228d8689c766ae95fb03bb019c9b1b6aeae/surface/tools/diagnostic_islands.py)
remain available at the measured revision. The
[interpreted study](../../../../docs/research/math-corpus-coverage/experiments.md#reuse-a-parsed-module-without-reusing-diagnostics)
compares complete reports and links to the raw samples.

## Time a failed edit and its repair with native binaries

The [compiled study](../../../../benchmarks/results/2026-12-11-surface-compiled-edit/README.md)
records the timings, build conditions and samples. It used the
[runner](https://github.com/vive-code-lang/vive/tree/5a2aaa63c35d8e9bb27e6ceda9fc380f5bea6320/surface/tests/editing/diagnostic-islands)
with [compiler sources and fixtures](https://github.com/vive-code-lang/vive/tree/d468b69e3b7985ba8fc662315871a37b0248cb09).
Use the [corrected build recipe](https://github.com/vive-code-lang/vive/blob/caea8723c6df46b5be1aca2260d70bd88c0aac60/surface/tests/editing/diagnostic-islands/README.md#time-a-failed-edit-and-its-repair-with-native-binaries)
with those revisions. Neither edit state met the study’s threshold for
switching to a snapshot. The typed replay measures no timings.
