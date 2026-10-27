# Definite expression contexts and private outcome inference

Peer review found two false rejections after the first scalar-binding repair:
adding `+ 0` around the call, or returning a different named sum from the tag-named
helper. Both become accepted by renaming only the helper. The reproduced failures
are private source-admission receipts, not runtime failures or unsafe acceptance.

Freeze these 55 literal cases before the repair. They cover scalar local/operand,
comparison, explicit conversion, condition, direct return, different-sum local,
match input, Result propagation and unknown constructor-argument contexts in both
declaration orders. Preserve zero, upper bounds and untouched outputs on traps.
The known helper named Value never has Value as an alternative of its own result;
that separate declaration ambiguity remains refused.

Definite value contexts can resolve a named function using its declared result.
Scalar operands likewise cannot require an unknown outcome constructor. A still
unknown private argument contract is different: choosing a same-spelled helper
must not invent the argument's nominal outcome type. Keep this distinction
explicit in the bounded inference pass instead of adding special cases for each
expression spelling. Unknown standalone constructors retain their refusal.

Require real Core admission, Reference/native output under both call strategies
and Clang/GCC O0/O2/ASan+UBSan, plus an admitted wrong-value mutation. Keep the
prior named-module evidence at its original pins and compare emitted Core for
that original cohort before deciding whether native execution needs repetition.
No new syntax, Core instruction, public ABI or native-proof claim follows.
