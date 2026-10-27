# Returned scalar results

This corpus was frozen at `5358380` before the Surface implementation. `returned.vive` specifies eleven small functions; the independent Python oracle imports no compiler and does not read generated code. Its 131 inputs distinguish ordinary `Ok`/`Err` values from traps, both payload domains, boolean payloads, invalid caller inputs, early loop returns, helper traps, and zero-argument entries.

The implemented bounded slice admits `Result[Scalar, Scalar]` return contracts and direct `return Ok(value)` / `return Err(value)`. Both arms are normal returns. The callable experiment transports a tag (`0` for `Ok`, `1` for `Err`) and one word payload through existing Core named outputs. A trap publishes neither output. Existing single-scalar exports retain their ABI.

This does not yet implement general sums, result-valued parameters/locals/calls, matching, propagation, nested/resource payloads or automatic cleanup. It does not choose a production representation. The existing hand-authored [Core control](../outcomes/README.md) remains separate prerequisite evidence.

```sh
./surface/vive check surface/tests/results/returned.vive
./surface/vive api surface/tests/results/returned.vive --entry narrow
./surface/vive emit-core-export surface/tests/results/returned.vive --entry route --output /tmp/route.vive
python3 surface/tests/results/replay.py --cc clang --lake /path/to/pinned/lake --artifacts /tmp/results --report /tmp/results.json
```

Build Core's pinned `vive` and `nativeC` tools first. The replay requires every stage: Surface CLI, Core admission, named-output reference execution and native O0/O2/ASan+UBSan. It runs both inline and shared calls, checks separate output sentinels on traps, detects an admitted wrong-tag mutation and follows a changed Surface payload through native execution. Detailed observations and generated Core/maps/C remain in the selected artifacts/report paths. Standalone Surface `run`/`build` still accept only scalar entries.

The [verified run summary](../../../docs/spec/results/surface-results.json) records both compiler runs and the existing scalar regressions. Detailed replay reports are kept with their generated artifacts; the summary does not replace the required integration run.

## Forwarding corpus, frozen before implementation

`forwarded.vive` and `forwarding_oracle.py` specify 167 independent inputs for the next bounded slice: `return helper(args);` when caller and callee have identical scalar `Result` contracts. Cases cover direct and transitive forwarding, mixed constructor/forwarding branches, loop exits, zero-argument helpers, both Boolean payload positions, two ordered scalar arguments, argument traps and callee traps. An invalid caller input must still reject even when the selected helper branch would return an ordinary error without reading that input. The oracle neither imports the compiler nor reads generated code.

This fixture is frozen before implementation; its presence alone does not claim support or passing Core/native execution.
