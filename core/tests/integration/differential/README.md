# Differential compiler tests

Run `make test-core-differential` from the repository root. The suite builds
the required tools, exercises the linked-call and foreign byte-view fixtures,
and runs a reproducible corpus of generated frame programs. It needs the
Core Lean toolchain, Python 3.11+ and a C compiler. Set `CC` to choose a
compiler. To run a larger or instrumented corpus after building the tools,
use the runner directly.

```sh
python3 core/tests/integration/differential/check.py --seed 19 --programs 16 --cases 256
python3 core/tests/integration/differential/check.py --cc clang --sanitize address,undefined
```

Each program reads and writes a mutable byte view in a loop. A branch selects
one of two arithmetic sequences. The corpus mixes checked and wrapping
operations, whole views, and subwindows that can fail their bounds check.
The first two programs exercise fixed cases. The remaining programs vary the
operators and operands. Every program gets fixed boundary inputs and the
requested number of random inputs. The generator's random state depends on
the seed and program number.

For each input, a Python integer model predicts the exit, result and final
bytes. Three executions must agree with it.

1. Reference runs the ordinary Vive provider through the
   [optimizer probe ABI](../../../tools/optimizer.md).
2. The native export uses the same Vive provider, compiled at `-O3`.
3. The same caller uses a C implementation through a trusted `noescape`
   declaration and the generated C header. Only that declaration receives a
   foreign grant.

The provider can write bytes and then refuse. The native caller checks that
the output sentinel survives refusal and that earlier byte writes remain
visible. The generated corpus tests this provider's contract. It cannot
establish the behavior of an arbitrary foreign library.

## Reproduce a failure

The runner stops at the first failure, exits unsuccessfully and prints the
temporary directory it preserved. That directory contains the source, inputs,
independent expectations and commands. A mismatch adds `failure.json` with
the disagreeing stage and case. A failed subprocess leaves its output streams.
Repeat with the same compiler, instrumentation and saved source.

```sh
python3 core/tests/integration/differential/check.py --replay /path/to/saved-program
```

For a mismatch with the ordinary provider, pass the recorded inputs and
expectation to `vive opt probe --save-case` and use the
[optimizer reducer](../../../tools/optimizer.md). For a foreign-only mismatch,
keep the selected provider and generated header with the reproducer. Successful
runs remove their temporary products.
