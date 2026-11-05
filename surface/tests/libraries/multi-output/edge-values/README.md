# Bool payloads and empty-input calls

**Bounded internal qualification; normal word/byte admission remains closed.**
This follows the [numeric arity qualification](../arities/README.md). The
[original candidate](PLAN.md) and its full-word literals remain separate from
the selected bounded32 profile.

## Executed profile

| Check | Bounded result |
| --- | --- |
| Modules | 48 input-bearing and 22 zero-input providers |
| Bool patterns | Every one-to-three-field Bool/numeric pattern containing a Bool; both tag orders and separate/shared slots |
| Programs | 840 Surface consumers plus 70 independent manual Core controls |
| Admission | 980 actual Core checks, including providers |
| Independent observations | 17,290 Reference / 51,870 native |
| Normal Surface gate | 210 actual CLI refusals; no normal Core/map publication |
| Native modes | O0, O2 and fatal ASan/UBSan |

Consumers return the full outcome or ignore it while preserving all active
payload checks. Each runs with ordinary/temporary/lazy locals and inline/shared
calls. Empty-input programs have genuinely empty signatures and calls. Four
providers also have no payload words on either exit. The manual wrappers use
explicit copies, guards, tags and padding without Surface emission.

Bool accepts exactly zero and one. Two and the largest transport word are not
truthy substitutes. The latter is supplied by a zero-input provider; it is not
an admitted full-range Surface numeric input. Mixed payloads keep their exact
field order, and inactive source words stay zero. Ignoring a passing dynamic
call returns the original first input; ignoring a passing zero-input call
returns seven. Scalar traps publish no output and preserve distinct sentinels.

## Corpus and trust boundary

Candidate literals were frozen at `04cf8ada`. Preflight found that its proposed
full-word source domain exceeds scalar-0's existing numeric bound. The separate
`a34cc032` profile selects 2,084 unchanged original literals, defers 576 wide raw
source cases and freezes 576 additional literals at the 32-bit boundary. None
of the deferred candidate answers was changed or counted as passing.

The receiver source is `51457288`, with unchanged Core tools from `76574402`.
The [complete receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/structured-word-calls/edge-values/qualification.json)
retain provider/manual/emitted Core, source/APIs/maps, commands and observations.
Repeated JSON values are interned losslessly; `evidence.expand` restores the
recorded data. Fifty original one-file Reference comparisons supplement the batch API.
The native observer takes runtime words and contains no expected answers.
Its [32 retained checks](../../../../../docs/research/results/structured-word-calls/edge-values/observer-controls.json)
detect output publication on failure and reject
wrong input arity/malformed batches for zero/three inputs and one-to-four outputs.

Fixture preflight also clarified Core list syntax: headers with no formals use
`in -`, while zero-operand calls keep an empty list. A suspected renderer bug
was disproved by actual Core admission; the temporary edit was reverted before
commit. Production Surface compilation, Core and paired specs are unchanged.

This finite profile is not every mixed-pattern pair, a full-word arithmetic
extension, stateful/provider-effect qualification, native proof, deployment-size
win or whole-agent minimum 2× result. The [five wrong translations](mutants.json), frozen at `f66f1e3f`, now also
pass their separate gate at `e11f62c6` / tools `76574402`: all 30 changed programs
pass Core admission and differ from the unchanged source oracle in 30 Reference /
90 native observations. They remove an ignored Bool guard, normalize truthy
values, skip an ignored invalid zero-input call, poison empty padding and swap
valid Bool fields. Their [receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/structured-word-calls/edge-values/admitted-mutations.json)
retain all 307 commands, original/changed Core and observations. Original maps
describe only the original programs. Four evidence groups reject altered or
missing work, weaker builds and false map/admission/input-arity authority.
Report-corruption tests remain distinct from executing the wrong programs.
Normal admission additionally needs an independently reviewed public contract,
malformed declarations, provider/edit/grant freshness and host/Fault controls.

## Reproduce

Use a clean source pin, matching built Core tools and a fresh ignored directory:

```sh
.venv/bin/python surface/tests/cross_layer/word_edges.py \
  --lake PATH_TO_CORE_LAKE --core-tools-built-from BUILD_REV \
  --artifacts .local/word-edge/replay

.venv/bin/python surface/tests/libraries/multi-output/edge-values/mutations.py \
  --lake PATH_TO_CORE_LAKE --core-tools-built-from BUILD_REV \
  --artifacts .local/word-edge/counterexamples
```

The runner appends receipts and atomically updates progress. Interrupted or
failed runs do not become passes. Only the completed counts and unchanged
source checks publish a passing report. Preserve the selected profile with its
numbers, because the broader candidate has a different meaning.
