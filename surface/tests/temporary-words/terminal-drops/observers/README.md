# Raw frames and fuel are observable

Mogball supplied these exact Core/Lean sources during the terminal-drop review.
They call `runHostObserved` and `runOpaqueObserved` independently, then search
fuel 0–15 for the first completed host invocation. The eight literal cases are
derived from the constants, declared outputs and instruction counts described
in `cases.json`. This is a later boundary holdout, not a preimplementation oracle.

The completed public outcomes and resource observations agree. The direct
opaque leaf frames differ in scratch occupancy; nested callers agree because
only their actuals are restored. Every shorter variant completes with one less
fuel unit. These differences must remain visible, not be normalized away or
counted as failed correctness checks. The pass cannot promise full-frame or
equal-fuel equivalence. No native execution is exercised by this observer.
