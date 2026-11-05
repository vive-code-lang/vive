# Structured-word faults and publication

**Qualified internal behavior gate; normal admission remains closed.** This follows the
[declaration gate](DECLARATIONS.md) and remains an internal experiment under
the [normal admission prerequisites](../ADMISSION.md). It changes neither
language, the default loader nor the reviewed Core boundary.

[faults.json](faults.json) contains literal providers, Source clients and 120
independently authored expectations across 16 modules. All providers passed
actual Core admission and declaration queries before any Source probe. Four
dynamic modules combine both alternative orders and separate/shared output
words. Twelve zero-input modules cover success, ordinary refusal, partial-write
Fault, invalid Bool, and empty-alternative refusal/Fault in both orders.

Two Source entries return the result or ignore it and return seven. Ignoring a
result does not erase a call, a selected payload guard or an explicit Fault.
Dynamic cases distinguish faults before writes, after one write and after all
outputs have been initialized. The partial-write case faults in a nested Core
procedure: neither ordinary continuation may resume. Invalid Bool/domain
payloads trap even when unused; invalid entry words trap before calling the
provider. Ordinary refusal reconstructs `Err`, with canonical zero padding.

## Receivers and observable boundaries

Freeze these obligations before implementing the receiver:

1. Requery each actual Core provider. Normal Source `check` and both export
   modes must still refuse without publishing Core/maps.
2. Emit all three storage forms and both call forms for both Source entries;
   re-admit the generated Core. Add separately authored manual Core adapters,
   with the same input/payload guards, as controls.
3. Run the Reference interpreter and retain `inputs`, `ok`, `words` and the
   complete normalized fault message. Match the frozen provider procedure and
   source line through Core's actual specialized-symbol/source-anchor map.
   Source names do not promise runtime symbol spelling. Source guard traps
   have `fault: null`; explicit Core Fault has a diagnostic and no ordinary
   output words.
4. Execute the emitted C at O0/O2 and fatal ASan/UBSan using a dimension-only
   observer. Sentinel-check every caller output on false. The native boolean
   ABI exposes no fault diagnostic: compare only `inputs`, `ok` and `words`,
   documenting that projection. Never fabricate native diagnostic parity from
   an observer's placeholder `fault: null`.
5. Retain all commands, Source/provider/manual/emitted Core, APIs/maps, observer
   text and observations. Reject incomplete or altered evidence. A failed or
   interrupted run remains incomplete; preserve its original answers and pin.

The finite gate has 192 Source artifacts and 32 manual controls,
840 Reference observations and 2,520 native observations. Provider/edit/grant
freshness, foreign authority, legacy replay, paired publication and whole-task
costs remain separate gates. This is no speed, deployment-size or
native-refinement result.

The receiver is [word_faults.py](../../../cross_layer/word_faults.py). It guards
the source revision and writes atomic progress plus append-only command/subject/
observation receipts into a new ignored artifact directory. Run from its clean
committed pin, with Core tools built from the recorded unchanged revision:

```sh
.venv/bin/python surface/tests/cross_layer/word_faults.py \
  --lake .local/spec-tools/lean-4.19.0-linux/bin/lake \
  --core-tools-built-from 765744029d50f126464c476913c4dae9939cb795 \
  --artifacts .local/word-faults/qualification
```

All 32 separately authored manual adapters pass actual Core admission. Four
dimension-only observer controls distinguish a correct false return from a bad
writer and verify the native schema for zero/one input and one/four outputs.
These preflights do not qualify Source lowering or execute the runtime matrix.

## Failed first run and diagnostic recovery

Receiver `7e8ca6d6` passed 240 Core admissions and 48 normal CLI refusals, then
failed its first Reference comparison. It assumed that diagnostics spell source
procedure names; public Reference preparation specializes them to generated
symbols. The failed report stays failed and native execution did not start.
The frozen behavior corpus `3ee094f8` is unchanged.

[WordFaultReference.lean](../../../cross_layer/WordFaultReference.lean) now
retains each actual specialized symbol and lexical fault site through public
Core declarations. Every site must map to the literal provider's exact source
procedure and line. Comparisons retain the complete message, using that recorded
symbol, rather than stripping the diagnostic or guessing a generated name.
Three unit groups reject missing, changed and duplicate anchors; a preflight on
the retained artifacts passes 96 observations. That preflight is separate from
the subsequent clean qualification below.

## Actual qualification

The fresh receiver at `82dfb22b4e6ed9ffb5bbff593468cc581fb11fc9`, with unchanged
Core tools built from `765744029d50f126464c476913c4dae9939cb795`, passes the
unchanged literal corpus frozen at `3ee094f8`:

| Check | Actual result |
| --- | ---: |
| Source exports / independently authored Core controls | 192 / 32 |
| Core admissions, including 16 providers | 240 |
| Normal CLI refusals without Core/map publication | 48 |
| Full Reference observations with source-anchored diagnostics | 840 |
| Native observations across O0/O2/fatal ASan/UBSan | 2,520 |
| Retained commands | 2,094 |

The [complete report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/structured-word-calls/admission/faults.json)
retains all commands, provider/Source/manual/emitted Core, APIs/maps, observer
text and actual replies. Native C generation records byte counts; its temporary
C files and binaries stay outside Git. The receiver normalizes machine paths to
`$VIVE_ROOT`, `$RUNS` and `$LAKE`. The public archive changes JSON formatting
only; it is the same run, not another measurement.

Four validation groups reject missing work, erased or invented diagnostics,
incorrect source anchors, altered independent intent, weaker sanitizer builds,
false publication/admission and inconsistent API/map/ABI/observer records.
Every native false return preserves the caller output sentinels, including
partial/full provider writes before Fault. Native results intentionally have
no `fault` field. These finite observations do not prove all C rendering correct
or grant foreign authority. Neither language nor normal admission changed.
