# Authored compression candidates

These three candidates are frozen source transformations of the same ordering
policy. Admission, behavior qualification and token counts are **unrun**.
The [materialization record](materialization.json) retains every exact edit,
original Git blob and complete wrapper copy; the [design](../PLAN.md) fixes
what may change and how to charge both languages.

| Candidate | Change |
| --- | --- |
| [A1](A1/source.vive) | Six scalar payload bindings; original declarations |
| [A2](A2/source.vive) | Existing checked wrapper module; explicit matches |
| [A3](A3/source.vive) | Both independent changes |

A2 and A3 each retain the complete original wrapper under its legal import
filename. Count that file once per closure, including unused functions.
The original negative Source/Core comparison stays unchanged. Actual Source,
Core and host-object qualification must precede tokenization; no byte reduction
alone establishes efficiency or correctness.
