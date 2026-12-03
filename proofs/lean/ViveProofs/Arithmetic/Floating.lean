-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Observation
import ViveProofs.Arithmetic.Floating.Nearest

/-!
# VC-007 · Binary32 and binary64

`decode_iff` describes the representation of each floating-point
value. `unpack_negate` gives the bit change of negation. `agrees_iff`
gives the arithmetic result policy. `nearestEven_iff` specifies the
rounding of any nonnegative rational number on a binary grid.
-/
