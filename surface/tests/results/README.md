# Returning and storing a Result

The [narrowing example](returned.vive) returns a stored
`Result<Small,Error>`. The caller can inspect either tag after a
successful invocation. A refused conversion leaves no stored result.

```sh
./vive signature surface/tests/results/returned.vive --entry narrow
./vive run surface/tests/results/returned.vive narrow 0
./vive run surface/tests/results/returned.vive narrow 3
./vive run surface/tests/results/returned.vive narrow 4
```

The three runs produce

```jsonl
{"status":"ok","result":{"tag":"Err","payload":[21]}}
{"status":"ok","result":{"tag":"Ok","payload":[3]}}
{"status":"err","result":null}
```

Every successful path must return a value. If `route` returns only
when `n == 0`, the compiler identifies the missing result by its
declared type. Return `Ok(n)` on the remaining path or refuse the
invocation explicitly.

## Replay the independent rows

Build Vive with the pinned Lake on your path. Choose a C compiler with
address and undefined-behavior sanitizers via `CC`.

```sh
python3 -m unittest surface.tests.component.test_results surface.tests.component.test_result_locals
CC=gcc python3 -m surface.tests.results.replay
```

Select one group with `--suite` or omit it for all six.

| Group | Rows | What the examples exercise |
| --- | ---: | --- |
| [returned](returned.vive) | 131 | Domain and boolean payloads, loops, calls without arguments |
| [forwarded](forwarded.vive) | 167 | Call chains and refusals in a callee or argument |
| [matched](matched.vive) | 241 | Selected arms, nested matches, loop exits and 16 scalar outputs |
| [locals](locals.vive) | 241 | Copies, replacement, shadowing, repeated selection and 16 scalar outputs |
| [local_holdouts](local_holdouts.vive) | 9 | Saved payloads and disjoint domains |
| [changes](replay.py) | 5 | Deliberately changed tags, payloads, copies and snapshots |

The original oracles describe the scalar observations of returned
variants as tag 0 for `Ok` and tag 1 for `Err`, followed by the
payload. In the replay a small Vive client checks raw input words,
calls the typed entry and makes that representation explicit. Rows
labeled `trap` by the oracles expect ordinary refusal and no machine
fault. The examples use checked arithmetic.

Reference checks the values, absence of faults and remaining
elements. C checks the output-pointer and returned-struct layouts
at O0, O2 and with sanitizers. A refused call preserves the pointer
sentinels and returns zero output fields in the struct. These checks
cover the finite rows. They trust the native compiler and runtime.

The [earlier guide](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/results/README.md)
records the original corpus revisions, experiments and failures.
