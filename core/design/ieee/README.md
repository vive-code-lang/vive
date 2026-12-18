# Binary32 and binary64 in Vive Core

Use `f32` or `f64` to select a floating precision. Import an encoding with `fp.from_bits` or round an integer with `fp.of_word`. For example, the word `0x80000000` encodes binary32 negative zero, and its numeric value is 2³¹. [Scalar rules](../../spec/SPEC.md#vc-007) · [Signed integer conversion](../../std/int_float.vive) · [Native export rules](../../spec/SPEC.md#vc-013)

Logical procedures and ambient formulas accept decimal literals such as `9.6`, `159.0` and `5.89e-3`. A typed destination, operand or parameter supplies the precision. An unannotated decimal local defaults to `f64`. An ambient formula uses its declared precision.

With `fn square<F:float>(y:F):F => y*y` and `x:f32`, `square(0.1) + x` rounds the literal, product and sum at binary32 precision. The same precision reaches the inner call in `square(square(0.1) * 2) + x`. The conversion sets the precision of an open floating result. For example, `f32(square(0.1))`, `f32(square(7))` and `f32(1 + square(7))` use binary32 throughout. In `f32(square<f64>(0.1))`, the literal and product round at binary64 before the conversion. A parameter such as `x:&F` lets an open floating expression compute at the selected precision before borrowing the value.

```text
fn scale(x:f32):f32 => x * 0.98
ambient fn adjust = f64.native_expr x0 * 2 + 9.6
```

Use `ambient fn` to give an operation a callable name. Arithmetic
expressions can use implicit ambient workers. Their generated names are
absent from source lookup, even in the declaring file.

The compiler rounds the exact decimal once to the selected precision, nearest with ties to even. Underflow is gradual, overflow yields signed infinity and `-0.0` preserves its sign. The caller's rounding mode does not affect the literal. Subsequent operations in an ambient formula still follow the selected native policy.

A whole decimal literal takes a known floating precision from a destination, a call parameter or the other operand. For example, `x:f32 := 18014399583223809` rounds directly to binary32, and `x * 2` multiplies at that precision. Floating columns and ambient formulas accept the same spelling. Write a decimal point or exponent to infer a float without a typed context. Outside an ambient formula or `static`, `7 / 2` gives the integer quotient 3. Hexadecimal literals and explicitly typed integer operands keep their integer types. Use `-0.0` to write negative zero explicitly.

A whole literal can take a floating peer’s precision through `min`,
`max`, a conditional or an unconstrained generic result. With only
whole operands, `min(7, 7) / 2` uses integer division. For a declared
`f32` result, `.(min(7, 7) / 2)` converts the quotient and gives 3.0.
`min(7, 7) / .(2)` converts the divisor first and gives 3.5.

In a logical procedure, use `static(expr)` to compute a floating constant at compile time. Use whole or fractional decimal literals, parentheses, unary minus, `+`, `-`, `*`, `/`, `sqrt` and `fma`. The expression cannot read a variable or invoke a declared procedure or constructor. Outside a constant expression, use backticks to call a procedure named `static`, `sqrt` or `fma`.

```text
pub fn third():f64 => static(1 / 3)
pub fn diagonal():f32 => static(sqrt(2))
pub fn rounded():f32 => static((16777216 + 1) - 16777216)
```

As with decimal literals, the context selects `f32` or `f64`, with `f64` as the default. Each operation rounds to nearest with ties to even. In `rounded` the sum rounds back to 16777216, so the result is zero. At `f64` the same expression yields one.

For a fixed unsigned column bound to `n`, `static({(n)} / 2)` inserts its integer value as decimal digits. If `n` is a word containing 7, the result is 3.5. Write `.(n) / 2` for ordinary floating division.

The compiler emits one `fp.from_bits` instruction. This sets no host exception flags and requires no floating-point admission check, even for an infinite or NaN result. Surrounding arithmetic still follows its ordinary or `with ambient` policy.

A `T:float` parameter takes its precision from the caller. Each parameter
can use a different precision. The [`rescale` function](../../tests/integration/integers/generic.vive)
imports bits and converts the result to the precision chosen by its
[caller](../../tests/integration/integers/precisions.vive).
In `y:f64 := as_float(x)`, the argument supplies `I:integer` and
the binding supplies `F:float`. The body `F(x)` rounds a signed or
unsigned integer once, even for an interval without a bit width.
In the other direction, use `I(x)` to truncate toward zero and
check the integer. The physical instruction is `int.cast dst x ?`.

A known numeric destination supplies the type for `.(x)`. In
`f32(1 + .(x))`, the inner conversion produces an `f32` before
the addition. With `x:f64` equal to 0.5, the result is 1.5.
`f32(7 / 2)` computes the integer quotient first and gives 3.0.

Pass a decimal or computed constant from a concrete caller. Here `x` fixes `T` to
`f32`, so the compiler rounds the square root to binary32 before the call.

```text
fn square_add<T:float>(x k:T):T => fma(x, x, k)
pub fn shifted(x:f32):f32 => square_add(x, static(sqrt(2)))
```

## Compare floating values

Use `==`, `!=`, `<`, `<=`, `>` or `>=` on operands of the same precision.
Ordinary comparisons leave host exception flags untouched, even for a
signaling NaN. The two zeros compare equal. If either operand is a NaN,
only `!=` is true. For example, `guard x >= 0` refuses a NaN while
`guard !(x < 0)` admits one.

`min(x,y)` and `max(x,y)` preserve `x` bit for bit on ties and unordered
pairs. To prefer the number when exactly one input is NaN, use the
[number extrema](../../std/ieee_order.vive) on the encodings.
[Example](../../tests/integration/ieee_bits/order.vive) ·
[Numerical key model](../../../proofs/lean/ViveProofs/Arithmetic/Order/Key.lean)

## Call a floating procedure

For `f32` and `f64` parameters, use a decimal rounded directly to the
declared precision or pass the exact bits. A result is the unsigned
bit pattern. Here the first input is 1.5 and the result is 4.0.

<!-- vive:run -->
```sh
d=$(mktemp -d)
echo 'pub fn affine(a b c:f32):f32 => a * b + c' > "$d/float.vive"
./vive run "$d/float.vive" affine bits:0x3fc00000 2 1
```

```json
{"status":"ok","result":1082130432}
```

Use `1.5 2 1` for the same result. To compare Reference and native
execution on a negative input, run `./dev probe "$d/float.vive" affine -1.5e+0 2 1`.
Both return `3221225472`, the binary32 bits of −2.0.

For negative zero use `-0.0`. For a NaN payload use `bits:WORD`
with an unsigned decimal or hexadecimal word. A pattern wider than
the parameter is an input error. C and borrowing Rust bindings
use unsigned 32-bit and 64-bit carriers. In Rust, use
`f32::to_bits` and `f32::from_bits` or their `f64` equivalents.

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
| Convert a number | `fp.of_word dst x` converts the integer at its declared signedness. A `word` or literal is unsigned. Use `i64_to_f64` to interpret a raw word in two’s complement. `fp.convert` changes floating precision explicitly. |
| Control rounding | `fp.add`, `fp.sub`, `fp.mul` and `fp.div` round each result to nearest, ties to even, with gradual underflow. `fp.fma` rounds the exact product plus addend once. |
| Compute a square root | `fp.sqrt` preserves signed zero and positive infinity. Negative nonzero inputs yield a quiet NaN. The reference brackets a finite root with adjacent representable values and compares the squared midpoint. |
| Inspect an arithmetic NaN | Each NaN-producing instruction may select any quiet representation. Subsequent reads see that stored representation. For a stable serialized NaN, normalize it explicitly. |

In a logical procedure, write `sqrt(x)` or `fma(a, b, c)`. In a
`with ambient` block these calls use the host environment and require
the file’s native grant. Otherwise they lower to `fp.sqrt` and `fp.fma`.
A [local function](../../tests/integration/ambient_f32/policy.vive) inherits
the arithmetic mode where you declare it. Calling it inside `with ambient`
preserves that mode.
An ordinary expression `a * b + c` still rounds the product before adding.

For example, the binary32 inputs `0x3f800400`, `0x3f7ff800` and `0xbf800000` produce `0xb2800000` with `fp.fma`. Separate multiply and add operations produce `0x00000000` because the intermediate product rounds before the addition. The retained probe includes this witness. [Scalar results](results-x86.json)

[Native lowering](../../Vive/Core/Native/Module.lean) records who calls a
worker. A public adapter can check the preconditions of the whole call.
A linked worker gets its preconditions from its calling convention.
An internal entry without either guarantee keeps the local checks. The
optimizer and the verifier see the same worker plan as the emitter.

When ordinary floating arithmetic is reachable, the native entry checks the thread’s controls before the first source effect. Supported x86-64 and AArch64 profiles require nearest-even rounding, gradual underflow and masked exceptions. Every synchronous foreign call in that execution restores the controls on success and refusal, even inside an integer helper in another native unit. Sticky exception flags remain observable. Bit-only exports can run without that arithmetic check. Private ambient operations deliberately observe the host rounding mode and have separate trust requirements. [Entry implementation](../../runtime/ieee_control.h) · [Pending x87 exception regression](../../bench/ieee/pending-x87.c) · [Ambient operations](../../spec/SPEC.md#vc-013)

For an ambient formula, the [checker](../../Vive/IEEE/Formula/Check.lean) assigns a scalar type to each positional input and result. The [Core signature](../../Vive/Core/IR/AmbientSignature.lean) maps these types to slots. The [C renderer](../../Vive/IEEE/Formula/Render.lean) uses the same expression tree and preserves its grouping. The [ambient adapter](../../Vive/Core/Native/Ambient.lean) binds the inputs and publishes the results. It shares [bit transport and casts](../../Vive/IEEE/C.lean) and [evaluation controls](../../Vive/Core/Native/Floating.lean) with [ordinary scalar emission](../../Vive/Core/Native/Scalar.lean).

## Independent packed arithmetic

A packed group performs the same operation on several independent loop iterations. [Clang's packed path](../../Vive/Core/Native/PackedLanes.lean) can keep the results of a group, including infinities and quiet NaNs, when every lane executes the same basic arithmetic at one precision. The supported operations are addition, subtraction, multiplication and division in binary32 or binary64. The memory ranges and refusal checks must admit the whole group.

Adjacent records can supply several inputs to a loop. When the result uses
all two, four or eight fields, the compiler can read whole records and
group their fields by column. A loop over eight doubles processes four
records at a time. This keeps fewer values live across the shuffle.
Each group of four adjacent doubles forms one side of a square transpose.
Narrow records can still use sixteen lanes. If the columns alternate byte
order in equal groups, the first shuffle can separate the two orders.
Compare the cost across
working sets with the [wide-record benchmark](../../../benchmarks/cases/core/optimizer/channel_dot_difference/README.md).
Each column retains its byte order, and each row retains its order of
arithmetic. The [shuffle proof](../../Vive/Core/Native/PackedTransposeProof.lean)
checks where every output lane came from. A short tail follows the
original read and write order.

Each operation rounds separately and accumulates exception flags. A multiply followed by an add keeps both rounding steps. An arithmetic NaN can differ in sign and payload from a scalar result. A later bitwise operation can even turn it into a signaling NaN, changing the exceptions from the next arithmetic step. A chain can skip replay only when every intermediate mask preserves the quiet NaN class. To produce stable serialized bits, normalize the final NaN explicitly.

If a loop adds two numbers and then discards the sum, a signaling
NaN must still set the invalid flag. Under both ordinary and ambient
arithmetic, the compiler keeps the result observable when later code
could hide it. This includes a word mask, a conditional choice and
a second store to the same view. An earlier refusal can prevent the
addition from running. [Example](../../tests/integration/ambient_f32/wide.vive)

The compiler can use the whole result of each such operation as a
register input at the end of a group. For a loop that also reads a
lookup table, it keeps each intermediate result in a separate
array. This lets the native compiler see which memory each read
can affect while preserving the flags of all the operations.
The [`lookup_pair` example](../../tests/integration/typed_lanes/maps.vive)
masks a product and a quotient together. On x86-64, GCC's maximum
alignment for the translation unit also sets the vector width when
it divides the group. GCC can use memory if registers are scarce. For a total map, each remaining iteration fits
inside the validated range. Its arithmetic can preserve status directly
before storing the selected value. A staged row uses the same fixed
extent for loads, saved results and publication. Only a directly
published row can take a dynamic number of columns. Complete groups
can reuse the outer pitch and bounds checks. For an incomplete row
the inner traversal handles the remainder. If an arithmetic effect relies on a published
result, GCC observes that destination through a read-only compiler
operand after the stores. This keeps the arithmetic live even when an enclosing caller
discards the whole row. The operand executes no load.

A mask that keeps all possible bits can use that same observation.
So can a choice that tests this result, returns it for every number,
and replaces only a NaN with another NaN. That includes normalization
to a canonical NaN. A filter that can discard a number still needs
the separate arithmetic observation.
[`changesOnlyNaNs_sound`](../../Vive/Core/Optimize/Loops/Lanes/FrontierProof.lean)
proves the classification on binary32 and binary64 words. The native
compiler is trusted to preserve the flags.

The row can stand in for per-element results only where the compiler
proves that each write survives. A single stream must have
[disjoint records on successive iterations](../../Vive/Core/Optimize/Loops/Lanes/Access.lean).
Only fields before every later write in the same record qualify. For
repeated indices, possibly overwritten fields or multiple output
streams, the worker observes intermediate results individually.

A deterministic packed loop can reuse the admission at a direct C entry. In a package, each call to a worker requiring default controls propagates that requirement to its caller. The public wrapper checks it on each invocation, including each run of a prepared frame. Within a call, arithmetic changes status flags and preserves controls. A worker thread inherits its parent's controls at creation. Assembly and foreign calls restore controls before returning. A callback runs with its invocation's saved controls and restores the provider's controls afterwards. The storage allocator and disposer contracts also require preserving the floating environment. These rules carry the entry condition to each deterministic loop. [Package calls](../packages.md#use-the-callers-floating-point-rounding-mode) · [Callback adapter](../../Vive/Core/Native/Callback.lean) · [Storage provider contracts](../../spec/SPEC.md#object-layout-and-allocation)

The [mixed C reader](../../Vive/Core/Native/FloatingC/Hosted/Routes.lean)
checks two things when the worker group contains ordinary IEEE
arithmetic. The public entry must test the thread's controls. Each
word adapter must save them before calling the provider and restore
them before branching on its status. The
[guarded response proof](../../../proofs/lean/ViveProofs/Renderer/Floating/Hosted/Words.lean)
uses the raw host reply on either return status. In
[`Environment.withControls`](../../../proofs/lean/ViveProofs/Renderer/Floating/Hosted/Environment.lean),
the first state component holds the control modes. The second holds sticky
flags and other effects. The returned state takes the first component
from entry and the second from the provider. A plain call uses the source
response directly. Both routes must agree on that response if they share
a symbol. The host implementation and register helpers remain trusted.

A Rust host accessor can unmask a trap during field projection, so a strict row using that binding checks controls again before packing. Internal adapters without an entry check retain the same local test. [Trap after projection](../../tests/integration/ambient_f32/probe.c)

The ambient [binary32](../../std/ambient_f32.vive) and [binary64](../../std/ambient_f64.vive) operators use the same rules for chaining and replay in a complete group of independent iterations. Each module requires its own foreign grant. Each loop checks the current thread controls without changing them. On x86-64, masked exceptions permit the caller's rounding and subnormal modes. Other targets require the default controls for this optimization. Reachable deterministic arithmetic still requires default controls at entry.

When an ambient operation can trap, the scalar path keeps each earlier
store visible to the signal handler. A failed operation does not publish
its result. Clang and GCC keep strict arithmetic operands in tied
registers so a loop optimization cannot fold `x - x` to positive zero.
For finite `x`, downward rounding gives negative zero. A scalar operation
reads each floating operand from its stored bits, applies the ordering
constraints to the floating values, then stores the result as bits. This
lets the C compiler keep intermediate values in floating registers.
Clang uses signal fences around the scalar expression or strict call. GCC orders register inputs
and results against memory accesses. For ordinary and ambient casts from
integers to floats, Clang retains the input’s range and GCC can read it
from a general-purpose or floating-point register. The checked width
and signedness determine the conversion. A strict comparison needs one
opaque operand in Clang to preserve the host’s treatment of subnormals.
Clang can reuse the other input when selecting a running minimum.
GCC orders both operands to preserve invalid exceptions for constant NaNs.
Comparisons and casts to integers can keep their results in integer
registers. The grouped path runs with traps masked.
The [ambient test](../../tests/integration/ambient_f32/probe.c)
checks which bytes were written at a trap and repeats row arithmetic under
all four rounding modes.

For a row of signed 32-bit integers, use `sext x raw 32` before `ambient_f32_from_i32(x)`. The [range analysis](../../Vive/Core/Optimize/Loops/Lanes/WidthProof.lean) proves that the operand fits, so the generated loop needs no per-element admission test. Both float precisions support signed and unsigned 32-bit conversions.

`ambient_f64_from_u64(x)` accepts the full unsigned range in a packed loop.
Integer zero converts to positive zero in every rounding mode, including
when the word comes from a 32-bit field. Conversion is exact through 2⁵³.
Larger words can round in the caller's mode and set the inexact flag.
Rounding `word.max` upward produces 2⁶⁴, which a checked conversion
back to a word refuses.
A grouped conversion back to an unsigned word also preserves the scalar
flags on subnormal inputs. After checking the range, both conversion
plans can use a signed cast for values made from integers or a ratio
of unsigned integers. Selections between these values and masks that
either keep every bit or give zero preserve this fact. An arbitrary
floating input keeps its unsigned cast. See the [rounding and refusal cases](../../tests/integration/ambient_f32/wide.c).

An inlined helper can branch on a different condition in each lane. For eligible ambient arithmetic, the compiler selects the inputs **before** it performs the operation. In a lane that skips a division, for example, the packed operation computes `0 / 1`. It cannot raise an exception from the unused divisor. An inactive conversion receives zero. The original inputs stay live, and nested conditions must all hold for a lane to use its real operands. Without explicit vector support the original branches run.

Run `./vive coverage core/tests/integration/ieee_bits/order.vive f32_compare`
to check the [six comparisons and two selections](../../tests/integration/ieee_bits/order.vive).
A typed comparison can write its Boolean result directly. Negation
applies to the prepared test, so `!(x < y)` includes unordered pairs.
For strict equality, the worker combines both encodings with bitwise OR
and clears the sign bit. If the encodings match, the result must be at
most the positive infinity encoding. Otherwise it must be zero.

With a decimal zero, only the other operand’s sign and magnitude matter.
Both zeros compare equal. NaNs fail every ordering test. For a repeated
operand, `x < x` is false and `x <= x` and `x == x` hold exactly when
`x` is a number. The [comparison proofs](../../../proofs/lean/ViveProofs/Arithmetic/Order/Boolean.lean)
cover these expressions, assuming zero magnitude for the known zero.

The `renderedWorker` proof follows the generic helpers through constant
folding and matches the emitted C workers. It preserves each Boolean as
zero or one through copies, XOR, word conversion and calls. Boolean
arguments must have those values. The proof concerns the workers.
Coverage of a public C wrapper is reported separately.

For a two-input Boolean result, the separate
[comparison certificate](../../../proofs/lean/ViveProofs/Renderer/Floating/Conversion/Order.lean)
checks the requested predicate, operand order and negation against the selected
graph. Every pair of input encodings then gives a unique, successful modeled
C worker result. The [numeric client](../../../proofs/lean/checks/Numeric.lean)
checks a generic equality and `!(x <= y)`. It rejects the proposed law
`x > y` for the latter because they differ on NaNs.

The [worker](../../../proofs/lean/ViveProofs/Renderer/Floating/Conversion/Order.lean)
and [public wrapper](../../../proofs/lean/ViveProofs/Exports/Floating/Exact.lean)
also have result laws for one typed input and a Boolean result. For the
second operand of `unarySchema`, use `.self` to repeat the input,
`.zero false` for positive zero or `.zero true` for negative zero.
Swap the requested comparison if zero is on the left.
The worker law requires an empty primitive list. The wrapper law assumes
a ready destination and no control check. For every input encoding,
including NaNs, it identifies the unique word stored at a successful return.

Run `./vive coverage core/tests/integration/ieee_bits/float_int_issuer.vive f64_as_Count`
to check a [generic float conversion](../../tests/integration/ieee_bits/float_int_issuer.vive)
to a named integer domain. The [mixed worker verifier](../../../proofs/lean/ViveProofs/Renderer/Floating/Flow/Integer.lean)
checks signed and unsigned integer operations using the [scalar rules](../../Vive/Core/Native/ScalarC/Layout.lean).
This covers checked casts, including refusal outside either bound, and bit
transfers at each width. A shift keeps the full count even when the data
uses a narrower representation. A signed input stored in a Reference word is
sign-extended from its C storage width. An unsigned input is zero-extended.
The proof recovers the live Reference result from the C object's value,
including an octet or a negative integer. When constant propagation leaves
only literals in an integer comparison or cast, the checked instruction
supplies the source width and signedness. The destination interval still
determines which casts succeed.

For `f64_as_Count`, look for `truncated_iff` under `renderedExport`.
The [proof of the guard](../../../proofs/lean/ViveProofs/Arithmetic/Floating/Truncation/Range.lean)
uses the first IEEE encoding at or above each integer cutoff, even
when that integer has no exact encoding. The [worker proof](../../../proofs/lean/ViveProofs/Renderer/Floating/Flow/Truncation.lean)
checks the parsed C guard and shift against the
[truncation formula](../../../proofs/lean/ViveProofs/Arithmetic/Floating/Truncation.lean).
For every input encoding,
the modeled C worker refuses NaNs and infinities. It truncates a finite
value toward zero and succeeds exactly when that integer lies in the
declared interval. Both signed zeros and fractions strictly between
−1 and 1 give the integer zero, which `Count` excludes.
For `f64_as_Count` and `f64_not_le`, the [numeric proof client](../../../proofs/lean/checks/Numeric.lean) checks the
[public result formulas](../../../proofs/lean/ViveProofs/Exports/Floating/Exact.lean)
against the original graph for the emitted C entry. With a writable destination
of the declared type, success publishes the integer or the Boolean word and
leaves all other caller storage unchanged. Refusal leaves the whole store
unchanged. These wrappers operate on bits without a floating-point control
check. The numerical result requires a match for the
[formula](../../../proofs/lean/ViveProofs/Renderer/Floating/Conversion/Truncation.lean)
in addition to the worker and wrapper proofs.

For the reverse conversion, run
`./vive coverage core/tests/integration/integers/precisions.vive temperature32`.
The [imported helper](../../tests/integration/integers/generic.vive)
rounds a signed integer to the selected precision. Its specialized C
worker can omit a failure label where a checked cast admits the entire
source representation. The verifier proves that this cast always succeeds.

Before truncating a group, the worker checks the float encodings against [proved integer bounds](../../Vive/IEEE/TruncationBounds.lean). A signed 32-bit cast accepts −2³¹ on the fast path. An unsigned 64-bit cast uses a signed conversion below 2⁶³. Other encodings may still succeed, including a small negative fraction that truncates to zero. The worker restores floating-point status and resumes the original loop before writing any part of that group. Only iterations through the first refusal can affect the caller’s buffers and flags. [Examples](../../tests/integration/ambient_f32/wide.vive) · [Native checks](../../tests/integration/ambient_f32/wide.c)

If a group needs replay, the worker restores the initial flags and `errno`, executes the group in order and resumes packed execution. The [Lean proofs](../../Vive/Core/Optimize/Loops/Lanes/FrontierProof.lean) cover the arithmetic chain, the replay predicates and two mask rules. Let `q` contain the exponent and quiet bit. A mask `m` preserves the quiet class if `(q & m) == q`. A conditional mask applied only when `(v & m) < t` leaves all quiet NaNs intact if `t ≤ (q & m)`. These rules cover clearing a sign and replacing subnormal results with signed zero. Native instructions and flags remain trusted. The [row comparison](../../bench/ieee/binary_rows.c) checks packed and scalar results, flags and `errno`.

On x86-64, a callback can arrive with an unmasked x87 exception pending.
Vive can switch to the export's saved controls and restore the caller's
controls without triggering that exception. The sticky flags remain visible.
If the controls are already correct, the runtime leaves them alone.
See the [reentry example](../../bench/ieee/pending-x87.c).

## Ordinary machine and native tests

For a quick regression, build Core and run the following from `core/` on Linux with Python 3, Clang, GCC, pthreads and libm. The harness exercises endian-aware byte transfers, generic storage, checked rejections, thread controls and callbacks. It saves the subprocess statuses in `commands.json` under the temporary directory. [Boundary runner](../../bench/ieee/check.py)

```sh
work=$(mktemp -d)
python3 bench/ieee/check.py --work "$work"
```

## Executable reference

The ordinary interpreter decodes finite values to an integer significand and a power of two, computes the exact intermediate, then rounds once. It chooses a canonical quiet NaN for arithmetic. Lean proves that each permitted scalar step preserves memory and unrelated slots and that bit-only operations have a unique result. The C compiler, native instructions and host controls remain trusted. [Bit layout](../../Vive/IEEE/Bits.lean) · [Rounding](../../Vive/IEEE/Encoding.lean) · [Arithmetic evaluator](../../Vive/IEEE.lean) · [Scalar step proofs](../../Vive/Core/ScalarReference.lean) · [Square-root proof](../../Vive/IEEE/Sqrt.lean) · [Decoded scale](../../Vive/IEEE/SqrtBounds.lean)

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
