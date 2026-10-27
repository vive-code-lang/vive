# Result propagation contract

This source and independent oracle are frozen before postfix `?` implementation.
There are 337 callable cases and 28 scalar clients. A fresh replay must pass actual
Surface → checked Core → reference and native output; parser acceptance alone is
insufficient. Expected values do not import the compiler or decode its source.

`Result[A,E]?` produces the scalar `A` on `Ok` and immediately returns `Err(e)`
from the containing function on `Err`, including error zero. That function must
return `Result[B,E]` with the **same nominal error domain**; `A` and `B` may differ.
Traps retain the private failure path and publish no outputs. Constructors still
need a complete explicit contract; named sums and scalar operands are outside
this operation. No implicit conversion, error wrapping or cleanup is specified.

The corpus covers copy snapshots, repeated local propagation, postfix precedence,
short circuiting, loops, left-to-right errors versus arithmetic traps, invalid
inputs and a callee returning to its own caller. Standalone scalar clients must
recover a helper's propagated error without returning from the outer function.
Additional negative source fixtures freeze admission restrictions separately.

The bounded cleanup connector will build on this ordinary error operation. This
corpus does not itself establish resource cleanup, cancellation or native fault
recovery. Token savings and whole-agent task cost require separate measurements.

Fixture correction after freeze `ec887f4`: the original `N(31) + 1` was a
compile-time constant error, not an executable trap. Both ordering cases now
call a helper that overflows a bounded local during execution. The oracle and
all expected outcomes are unchanged; this correction is recorded separately
from the implementation.
