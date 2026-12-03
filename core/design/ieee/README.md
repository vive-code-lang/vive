# Binary32 and binary64 in Vive Core

Use `f32` or `f64` for values in a Core procedure, record, resource or generic collection. The type selects the precision. To exchange a float through a word parameter, choose between importing its **bits** with `fp.from_bits` and converting its **numeric value** with `fp.of_word`. The distinction matters even for zero. [Scalar rules](../../spec/SPEC.md#vc-007) · [Signed integer conversion](../../std/int_float.vive) · [Native export rules](../../spec/SPEC.md#vc-013)

Logical procedures and ambient formulas accept decimal literals such as `9.6`, `159.0` and `5.89e-3`. Write digits on both sides of the point or include an exponent. A typed destination, operand or parameter supplies the precision. An unannotated decimal local defaults to `f64`. An ambient formula uses its declared precision.

```text
fn scale x:f32 -> y:f32 = x * 0.98
private ambient adjust f64.native_expr x0 * 4.8 + 9.6
```

The compiler rounds the exact decimal once to the selected precision, nearest with ties to even. Underflow is gradual, overflow yields signed infinity and `-0.0` preserves its sign. The caller's rounding mode does not affect the literal. Subsequent operations in an ambient formula still follow the selected native policy. Integer literals retain their usual meaning.

From the repository root with the [Core toolchain](../../README.md#try-it), run the [square-root fixture](../../bench/ieee/sqrt.vive).

<!-- vive:run -->
```sh
cd core
lake exe nativeC reference bench/ieee/sqrt.vive root32 2147483648
```

```text
{"status":"ok","result":2147483648}
```

The input word is `0x80000000`, the binary32 encoding of negative zero. The procedure imports that encoding, takes the square root and exports the result bits. The sign of zero survives both operations. A word above `0xffffffff` refuses at the binary32 import. Every word fits a binary64 bit import.

## Observable behavior

| If the program needs to… | Operation and guarantee |
| --- | --- |
| Preserve a serialized value | `fp.from_bits`, `fp.bits`, moves and byte transfers preserve every payload bit, including a signaling NaN. `fp.neg` toggles the sign bit. |
| Convert a number | `fp.of_word` converts the unsigned value of all 64 bits. For two’s-complement input use `i64_to_f64`. `fp.convert` changes floating precision explicitly. |
| Control rounding | `fp.add`, `fp.sub`, `fp.mul` and `fp.div` round each result to nearest, ties to even, with gradual underflow. `fp.fma` rounds the exact product plus addend once. |
| Compute a square root | `fp.sqrt` preserves signed zero and positive infinity. Negative nonzero inputs yield a quiet NaN. The reference brackets a finite root with adjacent representable values and compares the squared midpoint. |
| Inspect an arithmetic NaN | Each NaN-producing instruction may select any quiet representation. Subsequent reads see that stored representation. For a stable serialized NaN, normalize it explicitly. |

For example, the binary32 inputs `0x3f800400`, `0x3f7ff800` and `0xbf800000` produce `0xb2800000` with `fp.fma`. Separate multiply and add operations produce `0x00000000` because the intermediate product rounds before the addition. The retained probe includes this witness. [Scalar results](results-x86.json)

When ordinary floating arithmetic is reachable, the native entry checks the thread’s controls before the first source effect. Supported x86-64 and AArch64 profiles require nearest-even rounding, gradual underflow and masked exceptions. The caller restores its controls across both outcomes of a synchronous foreign call. Bit-only exports can run without that arithmetic check. Private ambient operations deliberately observe the host rounding mode and have separate trust requirements. [Entry implementation](../../runtime/ieee.h) · [Pending x87 exception regression](../../bench/ieee/pending-x87.c) · [Ambient operations](../../spec/SPEC.md#vc-013)

## Independent packed arithmetic

On an admitted thread, [Clang's packed path](../../Vive/Core/Native/PackedLanes.lean) can commit a complete group even when a lane produces infinity or a quiet NaN. The arithmetic must consist of binary32 additions, subtractions, multiplications or divisions. A result can directly feed another of these operations. A chain can also apply a constant mask to a result when its masked value falls below a threshold, provided the condition is false for every quiet NaN. Other word transformations between arithmetic steps retain the replay checks. Every lane must execute each operation. The byte ranges and refusal checks must already admit the entire group.

Each operator rounds separately. A multiply followed by an addition keeps both rounding steps and their signed zeros. The operators accumulate sticky exceptions across lanes and leave `errno` alone. Bit transport and negation retain their exact behavior. An arithmetic NaN can differ in sign or payload from a scalar result. Another basic arithmetic operation sees a quiet NaN regardless of its sign or payload. Bit operations can turn that NaN into a different class of operand and change which exceptions are raised. Normalizing a NaN for the final store still sees the chosen bits. This reasoning trusts the native compiler and host FP instructions. The [row comparison](../../bench/ieee/binary_rows.c) checks packed and scalar results, flags and `errno`.

Calls to the [ambient binary32 operators](../../std/ambient_f32.vive) use the same rules for chaining and replay in a complete group of independent iterations. Their module still requires the foreign grant. Each loop checks the current thread controls without changing them. On x86-64, masked exceptions permit the caller's rounding and subnormal modes. Other targets require the default controls for this optimization. With unmasked exceptions the original loop preserves the order of stores before a trap. Reachable deterministic arithmetic still requires default controls at entry. The [ambient comparison](../../tests/integration/ambient_f32/probe.c) repeats the row tests under all four rounding modes.

Other packed maps keep the existing replay checks. When needed, the worker restores the group's initial flags and `errno`, executes that group in order and resumes packed execution. The [Lean proofs](../../Vive/Core/Optimize/Loops/Lanes/FrontierProof.lean) cover both decisions. `Body.directBinary_sound` proves that every status-changing term in an eligible body is a basic binary32 operator. An operand can have status-preserving ancestors or come from an earlier binary32 result through zero or more conditional masks. For `(v & m) < t ? (v & d) : v`, `quiet_mask_identity` proves that `t ≤ (0x7fc00000 & m)` leaves every quiet NaN unchanged. This covers replacing subnormals with signed zero between arithmetic steps. `Body.nonfiniteChecks_cover` establishes what the replay predicates detect. These proofs do not model native instructions or their flags.

## Ordinary machine and native tests

For a quick regression, build Core and run the following from `core/` on Linux with Python 3, Clang, GCC, pthreads and libm. The harness exercises endian-aware byte transfers, generic storage, checked rejections, thread controls and callbacks. It saves the subprocess statuses in `commands.json` under the temporary directory. [Boundary runner](../../bench/ieee/check.py)

```sh
work=$(mktemp -d)
python3 bench/ieee/check.py --work "$work"
```

## Executable reference

The ordinary interpreter decodes finite values to an integer significand and a power of two, computes the exact intermediate, then rounds once. It chooses a canonical quiet NaN for arithmetic. Lean proves that each permitted scalar step preserves memory and unrelated slots and that bit-only operations have a unique result. The C compiler, native instructions and host controls remain trusted. [Arithmetic evaluator](../../Vive/IEEE.lean) · [Scalar step proofs](../../Vive/Core/ScalarReference.lean) · [Square-root proof](../../Vive/IEEE/Sqrt.lean) · [Decoded scale](../../Vive/IEEE/SqrtBounds.lean)

The independent scalar probe compares its Lean evaluator and a C probe with Berkeley SoftFloat. The retained x86-64 and Apple arm64 runs used 29,944 inputs. Arithmetic quiet-NaN payloads may differ, while transport and sign changes require exact bits. Each report identifies the host and counts the differences. [x86-64](results-x86.json) · [Apple arm64](results-arm64.json)

## Checked procedures

The straight-line region prototype preceded ordinary Core support. Its theorem `eval_permitted` applies to the region evaluator. Its original run compared 30,473 invocations per backend, including FFmpeg resampling compositions and DefraDB number projections, with seven checked refusals. The prototype used an earlier Core parser and slot representation. To rerun that study, check out the linked revision, run `lake build Vive.Values.Syntax` from its `core/` directory and follow the original replay with that build. To test how the current compiler handles the same operations, use the ordinary machine replay below. [Region results](results-regions-x86.json) · [Original region sources and replay](https://github.com/vive-code-lang/vive/blob/3d11f3dd56f2dbb067c9964335805956fe6232d8/core/design/ieee/README.md#replay) · [Resampling source](consumers/resample.vive) · [Number projection](consumers/number.vive)

## Replay

For the independent oracle on Linux x86-64, set `SOFTFLOAT` to an absolute path to a Git checkout of [Berkeley SoftFloat at the recorded revision](https://github.com/ucb-bar/berkeley-softfloat-3/tree/497c81c1f5016dc6ef5b3219ece2f3c261d4d8f1). Build Core first. Run from `core/` with Python 3, Make, Clang and GCC available. The first Python command produces the atomic input and oracle streams. The second uses those streams for the ordinary reference machine and generated C under both compilers.

```sh
work=$(mktemp -d)
lean="$(lake env lean --print-prefix)/bin/lean"
make -C "$SOFTFLOAT/build/Linux-x86_64-GCC"
python3 design/ieee/check.py --lean "$lean" --softfloat "$SOFTFLOAT" --work "$work/scalar"
python3 design/ieee/check_shared.py --lean "$lean" --core "$PWD" --corpus "$work/scalar" --work "$work/ordinary"
```

For a comparison on another native host, transfer the scalar corpus and run `python3 design/ieee/replay_native.py --corpus PATH_TO_CORPUS --work NEW_DIRECTORY` from `core/`. The replay uses the saved inputs and SoftFloat answers. [Atomic comparison](check.py) · [Ordinary procedure comparison](check_shared.py) · [Native-only replay](replay_native.py)
