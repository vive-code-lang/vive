# Contextual operation constants are not stored domain values

A real Surface lowering defect was confirmed after the finite full-word and
division qualifications. At `670663089`, Small=0..10 expressions `n+U` with n=1
and `n*2^63` with n=2 returned success0. Mathematical checked arithmetic requires
both to trap. U denotes the unsigned word maximum. The separately informed
[ten-case regression](../../surface/tests/numeric/contextual-literals/CONTRACT.md)
was frozen before the correction, including valid zero-product controls.

S0 permits literals to serve as operation constants without independently being
stored values of their contextual nominal domain. Contextual inference assigns
the arithmetic contract; it does not prove that an unstored literal fits that
contract's interval. The lowerer used the declared upper bounds to omit physical
carry/high-product checks and therefore ignored the larger actual literal.
Reference and native execution reproduced the wrong result because both executed
the incorrectly emitted wrapping operation. Independent mathematical answers
exposed the error.

The conservative correction bounds each operand by both its declared runtime
values and any actual compile-time integer constant. It leaves existing checks
and code unchanged when constants fit the declared upper bound. It does not
forbid valid expressions such as Small0 *2^63, infer a machine default, change
storage contracts or claim a new optimization result.

This distinction matters beyond one operator. Stored, passed and returned
numeric values retain their domain admission checks. Immediate constants, internal
physical scratch and checked Source values have different proof obligations.
Future interval analysis, compact storage and calling-convention summaries must
not import a contextual type as a value-validity fact before the required check.
Core receives explicit word operations and constants; its source/model/native
boundaries are unchanged. A correct Core proof does not supply the missing
Source-to-Core arithmetic argument.

The old finite evidence remains at its exact producing revisions. This new
combination was outside those corpora. Preserve pre-fix wrong results as negative
evidence, and retain separate authored Core controls and corrected Source runs;
neither agreement of two target executors nor additional counting is a substitute
for independently specified behavior.
