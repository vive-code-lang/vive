# Read-only windows through Surface helpers

Normal Surface helpers can accept `input[first..last]` at an explicit read-only
`Bytes` parameter. The helper sees that half-open window. Nested windows use
their immediate parent's origin and extent; ordinary return restores the parent.
This implements [S-LIBRARY-003](../../../../spec/SPEC.md#s-library-003) using
existing checked Core calls. Core's instructions, host grants and ABI are unchanged.

```vive
pub domain Byte=0..255;
pub sum Reply { Err, Ok(Byte) }
read_first(view input:Bytes)->Reply;
first(view input:Bytes)->Reply{return read_first(input);}
pub run(view input:Bytes)->Reply{return first(input[1..3]);}
```

With input bytes `10 20 30 40` in hexadecimal, `run` returns `Ok(32)`: the helper's
first byte is the parent's second byte. The checked Core provider is
[provider.vive](provider.vive); the complete source is [example.vive](example.vive).
The ordinary empty-view error remains distinct from a failed window preflight,
a returned-payload domain trap and a provider Fault.

## What the implementation preserves

- Endpoints are half-open positions, with contextual unsigned word literals.
  Nonliteral expressions retain their ordinary inferred domains and intermediate
  checks. Bounds are checked before later argument effects or helper entry.
- One incoming root per function, read-only synchronous access, and no stored,
  returned, escaping or mutable views. This does not admit resources or generics.
- Both requested call routes use real Core procedure frames when the selected
  entry reaches a helper-window call. `--calls inline` does not promise body
  inlining here. The two request paths are not independent lowering algorithms.
- Unrelated entries keep their existing emission. Export-name validation,
  private-operation entry gates and raw/internal refusals remain intact.
- Ignoring a call result cannot skip its active payload's domain guard.
  Declared nominal types named `Bytes` remain ordinary values.

Normal checking, API/context retrieval and both provider-aware and provider-free
body editors recognize the same rule. Their check replies still say Core
admission is `not-run`; successful source checking alone is not native execution.

## Qualification and provenance

The [initial contract](CONTRACT.md), [values](cases.json), [ordering histories](ordering.json)
and [review additions](additions.json) were frozen before local implementation
`213609254`. Source-window admission reuses existing notation; it changes no
numeric default. The former normal-profile refusals have an
[explicit supersession](adoption.json). Historical raw/internal fixtures retain
their original behavior.

| Gate | Retained result | Source revision |
| --- | --- | --- |
| Preimplementation baseline | 27 Source/provider cases, 86 commands, two emitted Core admissions | `b41146690` |
| Candidate admission | 34 Source/provider cases, 60 emitted Core admissions; 34 raw and two nominal controls | `89881f503` |
| Source runtime | 94 Reference and 564 native observations; 32 authority refusals | `18826bea3` |
| Independent manual Core controls | Four Reference and 24 native observations | `18826bea3` |
| Null pointer with empty input | Six native checks | `18826bea3` |
| Admitted wrong translations | Two Core counterexamples detected by Reference and native execution | `33fcc4f15` |
| Ordering-only Source edit | Same return values; exact changed native effect trace detected | `33fcc4f15` |
| Normal tools, imports and body edits | 48 Reference and 288 native observations; eight stale, three invalid edits, two export collisions refused | `a9e4a25ba` |
| Physical output-storage options | 24 additional Core admissions; admission-only evidence | `a9e4a25ba` |
| Fault/refusal port | 12 Reference observations and 72 native publication checks | `a9e4a25ba` |
| Older position corpus with explicit helper adoption | All 41 cases; 60 emitted Core admissions | `a9e4a25ba` |

Runtime uses freshly built Core tools whose sources match `213609254`, Lean
4.19.0 and Clang 18.1.8. Native observations cover O0, O2 and ASan+UBSan with
read-only inputs placed against either guard page. Output sentinels, unchanged
input bytes and exact scripted effect histories are checked separately.
The native Boolean ABI does not expose Reference Fault diagnostics.
Mutation witnesses use native O2 with the right guard-page placement; the wider
mode/placement matrix above applies to Source/manual/tool/Fault execution.

The manual Core/mutation controls were authored after the local prototype.
Tool/import/editor controls and the ported Fault histories came later still.
They are informed controls, not blinded or preimplementation evidence. The
initial manual Core source had an uninitialized temporary on a refusal edge;
[the explicit correction](manual-corrections.json) changes that source without
changing any expected result. Independent review tightened mutation detection
and dependency guards before the retained final replays.

All 1,123 Surface Python tests passed at this compiler implementation. Ten
additional receipt-corruption regression groups pass, including under optimized
Python. These counts describe different checks, not additional language features.
No measured token saving, speedup, size win, general borrowing system or
native-refinement theorem follows from this release.

## Retained receipts

The [receipt index](../../../../../docs/research/results/surface-helper-windows/summary.json)
records the separate pins and scopes. Raw command/observation records are kept
as deterministic compressed JSON:

- [Baseline](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-helper-windows/baseline.json.gz)
  and [candidate admission](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-helper-windows/admission.json.gz).
- [Reference/native runtime](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-helper-windows/runtime.json.gz)
  and [admitted mutation witnesses](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-helper-windows/mutations.json.gz).
- [Tools, imports and edits](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-helper-windows/tools.json.gz),
  [Fault/publication](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-helper-windows/faults.json.gz)
  and [older position corpus](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-helper-windows/positions.json.gz).

[evidence.py](evidence.py) checks retained runtime/mutation observations against
the authored oracles. Explicit exceptions keep validation active under Python
optimization; malformed, missing or changed observations are rejected.
This is a finite receipt check, not external execution authentication.

## Reproduce

Build Core's `vive`, `nativeC` and `declarations` executables using its pinned
toolchain. Record the actual build revision and use a fresh ignored artifact
directory for each receiver. From the repository root:

```sh
.venv/bin/python surface/tests/libraries/borrowed-bytes/helpers/run_runtime.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --artifacts .local/helper-runtime
.venv/bin/python surface/tests/libraries/borrowed-bytes/helpers/run_mutations.py \
  --lake /path/to/core/lake --runtime .local/helper-runtime \
  --artifacts .local/helper-mutations
.venv/bin/python surface/tests/libraries/borrowed-bytes/helpers/run_tools.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --artifacts .local/helper-tools
.venv/bin/python surface/tests/libraries/borrowed-bytes/helpers/run_faults.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --artifacts .local/helper-faults
```

Run the historical position admission receiver with `--phase candidate
--adopt-helper-windows` for this later boundary. The flag applies only the exact
recorded normal-helper supersession; it never enables a compiler feature.
Old baseline replays require their original compiler revisions. Retire finished
executables after preserving reports and checking for active consumers.
