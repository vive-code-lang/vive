# Checked word division

Use `divmod q r a b else refused` in a typed Core procedure to compute the quotient and remainder of two unsigned 64-bit words. For `a = 17` and `b = 3`, success writes `q = 5` and `r = 2`. For `b = 0`, control moves to `refused` with both destinations as they were before the instruction. The explicit two-edge spelling is `divmod q r a b -> done refused`. [Core arithmetic rules](../../spec/SPEC.md#typed-records-and-storage)

The two destinations must be distinct word slots. Inputs may be literals or live words, and both are read before either output is written. For example, `divmod b a a b` puts the quotient in the old divisor slot and the remainder in the old dividend slot. A live read loan permits the borrowed word as an input and prevents assigning to it. A nonzero literal divisor makes only the success edge reachable during slot checking, though a named refusal target must still resolve.

## Observe both outcomes

Run from `core/` with the [pinned Lean toolchain](../../lean-toolchain). The [fixture](divide.vive) takes four inputs in order, the dividend, divisor, mode and part. Mode `0` uses fresh destinations and propagates refusal. Part `0` returns the quotient and part `1` returns the remainder.

```sh
lake exe nativeC reference bench/word-division/divide.vive divide 17 3 0 0
lake exe nativeC reference bench/word-division/divide.vive divide 17 3 0 1
lake exe nativeC reference bench/word-division/divide.vive divide 17 0 0 0
```

The first two observations should have `status` equal to `ok` and results `5` and `2`. The third should have `status` equal to `err` and a null result. To check the C export with a separate oracle, run the [driver](check.py) from the same directory with Python 3 and GCC.

```sh
lake build vive nativeC
CC=gcc python3 bench/word-division/check.py --sanitize
```

The driver checks ordinary and aliased destinations against Python's `divmod`, compares the reference results, and checks that a refused C call preserves the caller’s output sentinel. It also checks the diagnostics for overlapping destinations and writes through an active loan.
