# Numeric structured-result coverage

**The internal numeric matrix passes. Normal structured-word and byte admission
remain closed.** This completes the execution gap in the earlier
[three-field experiment](../PLAN.md). The separate gate for admitted wrong
translations is still pending; report-corruption tests do not replace it.

## What actually ran

| Check | Result |
| --- | --- |
| Exit arities | All 16 pairs of zero to three numeric fields |
| Physical layouts | 25 shapes: separate interleaved fields and the nine possible shared-slot pairs |
| Surface modules | 50, covering both `Err, Ok` and `Ok, Err` tag assignments |
| Execution subjects | 600 Surface consumers plus 50 independent manual Core controls |
| Core admission | 700 accepted programs, including the 50 providers |
| Independent behavior | 8,320 Reference / 24,960 native observations |
| Original Reference route | 75 additional observations match the batch runner |
| Normal admission | 150 actual CLI refusals; no normal Core/map output published |
| Previous 3/0 control | Fresh 160 Reference / 480 native observations, recorded separately |

Each Surface consumer runs with inline/shared calls and ordinary/temporary/lazy
storage. Native profiles are Clang `-O0`, `-O2` and fatal ASan/UBSan. Every active
payload field is tested at both bounds and outside its contract, including when
the caller ignores the result. Inactive words stay zero. Empty alternatives
publish only their tag and padding. The provider changes and consumes its input
formals; the ignored-result consumer returns the caller's original seed.

The native observer receives only input words. Distinct output sentinels catch
publication on a scalar trap. Manual Core wrappers use explicit input copies,
per-exit tags, active guards and padding; they are not emitted by Surface.
The Reference runner batches the public checker/Reference API, with six selected
programs also executed through the older one-file runner. Neither observer reads
the expected answers. The [1,280 literal cases](cases.json) were frozen at
`fc514362`, before the receiver.

## Provenance and limits

The matrix source is `2e3cccb3`, with Core tools built from `76574402`. The old
3/0 replay retains its own `76574402` source/tool pin. The
[matrix receipts](../../../../../docs/research/results/structured-word-calls/arities/qualification.json)
and [legacy replay](../../../../../docs/research/results/structured-word-calls/arities/legacy.json)
preserve commands, source/APIs/maps and observations. Repeated JSON values are
interned losslessly; `evidence.expand` reconstructs the complete recorded data.
No binaries, private credentials or chat history are included.

The first matrix attempt stopped before runtime because the private emitter's
metadata assumed every result had a structured width. The repair reports one
word for scalar returns. It changes neither production compilation nor the
frozen oracle. Failed setup runs are not passing evidence.

This is finite numeric coverage. Bool payloads, zero-input prototypes, arbitrary
views/resources and provider-aware editing need their own gates before a broader
normal contract. It establishes no general native-refinement theorem, runtime
speedup, complete deployment reduction or whole-agent minimum 2× result.

## Reproduce

Build the selected Core tools and use a fresh output directory:

```sh
.venv/bin/python surface/tests/cross_layer/word_arities.py \
  --lake PATH_TO_CORE_LAKE --core-tools-built-from BUILD_REV \
  --artifacts .local/word-arity/replay
```

The runner writes append-only command/source/observation receipts and atomic
progress. A crash leaves an incomplete run. Only the final full-count/source
checks publish a passing `report.json`; never treat an old `running` checkpoint
as success. Keep the source and Git HEAD unchanged during the pinned campaign.
