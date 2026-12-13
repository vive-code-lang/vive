# Typed record snapshots

The [checked client](checked.vive) supplies the private parameter types.
It varies the result annotations and checks seven [frozen numeric
outcomes](CASES.json) in Reference and native C. The caller can keep
a copy of a nested record after replacing its original or passing it
to a helper with a `val` parameter. Field names alone cannot choose
between two distinct record declarations.

After building the Core test tools, run the typed client from the repository root.

```sh
python3 -m unittest surface.tests.component.test_record_input_inference
```

## Draft input inference

The following measurements and commands concern the older draft. Its
[original clients](https://github.com/vive-code-lang/vive/tree/b3bdbee799ee4c6558ad626763c4d8894220775e/surface/tests/records/inference)
varied the input annotations.

The [contract](CONTRACT.md), paired [Sources and expectations](CASES.json) are
frozen before implementation. Root adopts exact private nominal input inference
from calls, annotated locals and explicit returns. No field-name/shape guessing,
implicit public boundary, owner/loan/host inference or result inference is selected.

Three explicit/inferred pairs cover scalar, nested and module records. An informed
anchor Source also tests return/local facts and a call-only reader. All seven
runtime rows explicitly reuse previous values; no new numeric oracle is invented.
Six refusal cases preserve ambiguity/nominality and existing public/Core/owner
rules. Input freeze `b3bdbee79` precedes implementation. Nine Source methods pass,
including separate informed unknown-field and assignment-only controls. Actual
Core/Reference/native replay passes14 Reference/28 native observations across
inline/shared and O0/O2; all seven rows are explicitly reused values. Annotation reduction alone is not
a minimum2× agent-task efficiency or native performance/proof result.


The explicit/inferred pairs emit identical Core text, with matching structural
source maps and resolved canonical context. Forty-five focused normal and65
optimized methods pass. Paired draft113/contract124 passes. Existing guarded
value-copy transport is reused; no backend or Core source-lock change is needed.
The initial Source/runtime refusal at the old explicit-input restriction remains
retained for the next batched evidence checkpoint. Broader tool/editor/cost gates
remain separate.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_record_input_inference
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-record-inference \
  --lake /path/to/lake --packet surface/tests/records/inference
```
