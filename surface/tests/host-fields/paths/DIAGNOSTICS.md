# Diagnostic adoption before path implementation

The independent CASES at `b53b6d78c` preserve proposed codes and all literal
Sources/answers. Root adopts those codes before implementation, with one explicit
exception: **N07-store-child expects S_UNSUPPORTED**. An unannotated host-record
projection is not a Source value in this bounded connector, so its nonleaf
expression rejects before any local can be created. Existing explicitly annotated
incoming-root storage retains S_VIEW. This is a selected diagnostic boundary,
not an output-derived change to a passing oracle.

N08 derived-child actuals remain S_VIEW under the existing whole-root argument
rule. N09 host results remain S_UNSUPPORTED under preflight. N10 canonical
whole-root mismatch remains S_TYPE. A01/A02/A04 unavailable/malformed schema
closure remains S_TYPE at provider validation. Complete recursive authority and
eight-step finite paths are Source-only positives;65steps expect S_LIMIT. No
cyclic Reference/native input or borderline64-step admission claim is made.
