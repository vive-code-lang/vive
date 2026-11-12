# Exact private record input inference

The [contract](CONTRACT.md), paired [Sources and expectations](CASES.json) are
frozen before implementation. Root adopts exact private nominal input inference
from calls, annotated locals and explicit returns. No field-name/shape guessing,
implicit public boundary, owner/loan/host inference or result inference is selected.

Three explicit/inferred pairs cover scalar, nested and module records. An informed
anchor Source also tests return/local facts and a call-only reader. All seven
runtime rows explicitly reuse previous values; no new numeric oracle is invented.
Six refusal cases preserve ambiguity/nominality and existing public/Core/owner
rules. Execution is UNRUN at this checkpoint. Annotation reduction alone is not
a minimum2× agent-task efficiency or native performance/proof result.
