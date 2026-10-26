# Checked word division

Core Values procedures that import `storage` can use
`divmod quotient remainder dividend divisor else failed`. The four operands are
unsigned 64-bit words. The two distinct destinations can be live or vacant slots.
The dividend and divisor can be live slots or literals. On success the quotient
rounds down and the remainder is less than the divisor. Both results are computed
from the original inputs, so either destination may reuse an input slot. A zero
divisor follows the failure edge and leaves both slots unchanged. An active read
reference permits reading its word as input and prevents using that word as a destination.

The explicit branch spelling is `divmod q r a b -> done failed`. These forms
belong to the Core Values instruction language. Surface and the root numeric
frontend have separate grammars.

From `core/`, build `vive` and `nativeC` and run
`python3 bench/word-division/check.py --sanitize` to compare the reference and C
paths against Python's integer division.
