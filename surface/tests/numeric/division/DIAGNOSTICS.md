# Division diagnostic adoption

Owner choices before division implementation; preserve the original input packet
at `b75c232b4` and earlier scalar forecasts.

The eight proposed refusal codes are adopted: fully constant zero division or
remainder and constant intermediate-domain failure use S_CONSTANT; numeric
operators on Bool and distinct nominal domains use S_TYPE; unanchored numeric
locals use S_INFERENCE. A dynamic left operand with literal-zero divisor remains
admitted under existing operand rules and traps after operand evaluation.

The older scalar-pipeline `pub f(n:N)->N { return n / 2; }` in N=0..10 is promoted
from S_UNSUPPORTED to an explicit positive Source control. Keep that original
literal in the new test; its historical unsupported forecast remains available
at `043478d8e:surface/tests/component/test_scalar_pipeline.py`. No unrelated
rejection is relaxed, and no signed/float/modular/default arithmetic is added.

Post-integration compatibility found two original count-study division refusals
(`existing-while-division-stays-unsupported`, `count-bound-division-stays-unsupported`).
Both are deliberately promoted to Source positives now that division is global;
the original corrections.json bytes/forecasts remain unchanged. The separately
frozen informed loop-composition packet supplies new manual finite behavior
expectations, including repeated condition division; it is not original28/6
evidence or a count-domain/capacity expansion.
