# Integers and ranges

Use a range to say which values are legal. Add a width when an interface requires a particular representation. In the [update fixture](kernels.vive), both types accept values from −40 through 100, inclusive. A `Score` field occupies one byte and a `WideScore` field occupies four.

```vive
pub type Score = range<-40,100>
pub type WideScore = range<-40,100,i32>

pub fn update(x delta:Score) -> result:WideScore => x + delta
```

Built-in numeric names such as `u8` denote conversions. A typed command
reports `S_NAME` on a function header that reuses one of those names.
Give the helper its own name, as in `fn to_byte(x:u16):u8 => u8(x)`.
For a generic helper, choose a distinct type parameter such as
`T:integer`. An invalid parameter or unknown bound produces `S_TYPE`
at the declaration. In an integer return such as `return total`, an
unknown name gives `S_NAME` at `total`. A local introduced with `:=`
inside an `if` is visible only in that branch.

The header reader checks interval bounds before a body can refer to them.
For `domain Key = 5..5`, it reports `S_TYPE` at the declaration because
the exclusive upper limit leaves no values. Use `domain Key = 5` for a
single value. An interval that includes negative values must fit in
`i64`. A nonnegative interval must fit in `u64`.

An explicit `invoke` resolves computed inputs in the caller’s scope.
For example, [`shrink_bytes`](../../../std/native/once_bytes.vive) passes
`max(size 1)` to `resize_payload`. The call requests at least one byte,
even when the requested size is zero.

Pass Boolean arguments as JSON `true` or `false`. Equal flags give
a successful `false` result. The `status` field distinguishes that
answer from a refused comparison.

<!-- vive:run -->
```sh
./vive run core/tests/integration/integers/kernels.vive --entry flags_differ --inputs '[true, true]'
```

```json
{"status":"ok","result":false}
```

To increment a byte `x` when a Boolean `on` is true, use `x +% on`
for a byte result that wraps at 255. Widen first with `word(x) + on`
to keep 256. The [Boolean operand example](../source_forms/logical_calls/scalars.py)
also uses a predicate, a shared Boolean and a static signed sum.

## Choose a bit width

`T.min` and `T.max` have type `T`. For a byte, `u8.max +% 1`
wraps to 0. Use `word(u8.max) + 1` to get 256. Layout queries
such as `u8.bit_width` produce words, so `u8.max + u8.bit_width`
gives 263. The [bound and layout example](../source_forms/logical_calls/scalars.py)
uses the same operations with an alias, a static row and a generic procedure.

[raw_sum](generic.vive) adds two byte values during expansion.
`u8.from_bits(-1)` is 255. `Octet.max.bits` is also 255, with type
`word`, so the sum is 510. In the procedure, `x +% 1.bits` adds at
word width even when `x` is 255. To narrow the result, `u8(n)` checks
the value and `u8.from_bits(n)` keeps the low byte.

<!-- vive:run -->
```sh
./vive run core/tests/integration/integers/generic.vive --entry raw_sum --inputs '[255]'
```
```json
{"status":"ok","result":766}
```

In [uniform](generic.vive), `static width := u8(4)` sets the size
of a bit window. `word.max.bits[..width]` gives 15 during expansion.
`x.bits[k,width]` reads the same number of bits at the signed start
`k`. For −2, bits 4 through 7 are all ones. A negative start refuses.

<!-- vive:run -->
```sh
./vive run core/tests/integration/integers/generic.vive --entry uniform --inputs '[-2, 4]'
```
```json
{"status":"ok","result":1}
```

## Reuse a named integer during expansion

In [selected](generic.vive), `Distance` runs from −3 through 31.
`static last := Distance.max - 1` binds 30 with type
`Distance`. The guard accepts −3 or 30. The count in
`u8(1) <<% Distance(-1)` reduces to 7 at the data width, so the
selected result is 128. `Distance` itself has no bit width.

<!-- vive:run -->
```sh
./vive run core/tests/integration/integers/generic.vive --entry selected --inputs '[-3]'
```

```json
{"status":"ok","result":128}
```

An imported fragment resolves its own type names where it was defined.
A type you supply as an argument resolves where you call it.
The [static expression proof](../../../../proofs/lean/ViveProofs/Parser/Layout/Static/Expression.lean)
relates each selected integer operation to its result and width requirements.
For a resolved binary operator and type, the [arithmetic proof](../../../../proofs/lean/ViveProofs/Arithmetic/Static.lean)
compares the static result with the corresponding Core Reference instruction.
They agree on refusal and on the encoded result when the domain and operands
fit their representations and the type admits the operation. A shift count
can have its own signed or unsigned representation.

## Observe a refused update

From the repository root, run the same entry twice.

<!-- vive:run -->
```sh
./vive run core/tests/integration/integers/kernels.vive --entry update --inputs '[34, -40]'
./vive run core/tests/integration/integers/kernels.vive --entry update --inputs '[100, 1]'
```

```text
{"status":"ok","result":-6}
{"status":"err","result":null}
```

The return type widens the stored value because every `Score` fits in a `WideScore`. The addition produces a `Score`, so 101 takes the refusal edge before the conversion to `WideScore`. Both invocations of the interpreter exit successfully. The JSON status describes the program’s outcome.

The generated C entry takes two `int8_t` inputs and an `int32_t *` for the result. It validates the inputs before calling the worker. On refusal it returns `false` and preserves the caller’s result slot.

Run `./dev check source --match integers/scalars.py` from the root to build and run the [scalar cases](scalars.py). They compare both calls against Reference and C, then pass an out-of-range input directly to C and check that the output still holds its sentinel. Reference admits each source once and decodes the arguments and results as `vive run` does.

Use `--match integers` for the [complete suite](check.py), including [source diagnostics](admission.py), [native storage operations](storage.py) and [proof coverage](proofs.py). Only the proof client requires `viveCoverage`.

## Choose an operation

The fixed-width types are `u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64` and `i64`. Without an explicit width, the compiler chooses the smallest standard width that covers both endpoints, using a signed representation when the lower endpoint is negative.

| Operation | Result or refusal |
| --- | --- |
| `+`, `-`, `*` | Refuse if the result falls outside the legal domain. |
| Division and remainder | Refuse a zero divisor. Signed division truncates toward zero. For the signed minimum and −1, division refuses and remainder gives zero. |
| Checked shifts | Refuse a negative count, a count at least the bit width, or an out-of-domain result. Signed right shift extends the sign bit. |
| `+%`, `-%`, `*%` | Compute modulo the width. Wrapping and bitwise operations require an unrestricted result type. |
| `<<%`, `>>%` | Reduce the shift count modulo the data width. |

The data determines the width. The count can have any integer type,
including a separate type parameter.

```vive
fn shift<T:integer,K:integer>(x:T, k:K):T => x >> k
pub fn shifted(x:i8, k:i16):i8 => shift(x, k)?
```

`shifted(-7, 1)` gives −4. A count of 256 refuses even when `x` is
zero. With `>>%`, 256 would leave the byte unchanged because it is a
multiple of 8. Run `./vive coverage core/tests/integration/integers/generic.vive shifted`
to inspect the checked source and specialization.

## Core instructions

Each opcode starts with `int.` and takes the destination first. A binary operand may be a literal of the selected representation. For `shift_left`, `shift_right`, `shl` and `shr`, a count literal must fit `word` or, if negative, `i64`. `word` supports unsigned Core operations and integer conversions in both directions. A full unsigned octet is the `u8` element type.

| Opcode after `int.` | Meaning |
| --- | --- |
| `set dst src` | Copy the same type or assign a literal that fits. |
| `cast dst src ?` | Preserve an integer or truncate a finite float toward zero. Refuse if the result is out of range or the input is nonfinite. |
| `bits dst src` | Convert modulo the destination width. A negative source sign-extends when widened. |
| `add`, `sub`, `mul`, `div`, `rem`, `neg`, `shift_left`, `shift_right` | Check the result and provide a refusal edge. |
| `wrap_add`, `wrap_sub`, `wrap_mul`, `and`, `or`, `xor`, `shl`, `shr` | Operate on fixed-width bits. |
| `eq`, `lt`, `le` | Compare equal-typed operands and produce a boolean. |

Reference checks operations on mathematical integers. For a checked cast
to a refined integer, generated C compares the input with the bounds
that exclude values of the source representation. It combines the
comparisons into one refusal test before assignment. In `position`,
the permitted values are 1 through 255. In `below_zero`, no unsigned
input fits the negative destination, so the cast always refuses.

A cast to a plain, narrower integer uses one overflow test. For a
plain destination of the same or greater width, only a change in
signedness can exclude inputs. For example, `word(x)` for `x:i8` rejects
negative values. On refusal the destination keeps its previous value.

[Floating inputs](../ieee_bits/float_int_issuer.vive) use the same opcode.
For example, −0.75 converts to 0 if the destination admits zero.
The [guard](../../../Vive/Core/Truncation.lean) works on IEEE encodings.
For binary64 and an interval containing zero, a left shift drops the sign
bit and doubles the unsigned encoding of the magnitude. The
[proof](../../../../proofs/lean/ViveProofs/Arithmetic/Floating/Truncation.lean)
relates the comparisons and the truncated result to the original value.

C lowering and the host compiler sit outside the scheduler theorem. See the [Core arithmetic contract](../../../spec/SPEC.md#physical-values-and-arithmetic).

## Check the rendered C statement

Run the statement reader from `core/`. It checks the [integer](kernels.vive) and [strided bitmap](strided-bitmap.vive) fixtures together.

```sh
lake exe renderedIntegers
```

For each selected checked integer instruction, the reader invokes the ordinary emitter and parses its complete C statement, including the jumps. The [validation theorem](../../../../proofs/lean/ViveProofs/Renderer.lean) applies when the parsed code matches the required operations. Given a typed Core frame, corresponding input objects and a writable destination, executing the text in the scalar C model reaches the same successor as Reference. Refusal preserves the entire outer store. Success changes the destination, which can itself be an input. Preserving other live slots requires their addresses to be distinct from that destination. The [test](Rendered.lean) also changes the signed division guard and checks that the validator rejects the altered C.

The [parser](../../../Vive/C/Scalar/Parser.lean) consumes one statement fragment and returns [typed scalar syntax](../../../Vive/C/Scalar/Syntax.lean). [`execText`](../../../Vive/C/Scalar/Interpret.lean) reads and executes the complete fragment. The [integer model](../../../Vive/C/Scalar/Values.lean) uses a 32-bit `int`, exact-width types, two’s-complement narrowing, arithmetic signed right shift and signed `__int128`. It applies integer promotions and usual arithmetic conversions, including to both result types of a conditional. For example, `UINT32_MAX + 1` wraps to zero before assignment to `uint64_t`. The unsigned shift `UINT64_MAX >> 63` yields one. Undefined arithmetic has no result. The [store model](../../../Vive/C/Scalar/State.lean) tracks initialized objects and gives block locals separate storage. The [action evaluator](../../../Vive/C/Scalar/Execution.lean) writes the converted result of an overflow builtin before branching on its flag. [C11 draft, §§6.3.1, 6.5 and 6.8](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf), [GCC integer implementation](https://gcc.gnu.org/onlinedocs/gcc/Integers-implementation.html), [GCC overflow builtins](https://gcc.gnu.org/onlinedocs/gcc/Integer-Overflow-Builtins.html), [Clang checked arithmetic](https://clang.llvm.org/docs/LanguageExtensions.html#checked-arithmetic-builtins)

The C frontend’s interpretation of the admitted syntax and standard macros, pointer validity, `restrict`, and the target compiler and runtime are assumptions. The statement theorem stops at its outgoing label. The surrounding function, export adapter and optimized machine code have separate obligations.

## Check a complete rendered worker

From the repository root, query the refined addition and cast.

```sh
./dev coverage core/tests/integration/integers/kernels.vive update
```

Read `exports[0].proofs.renderedWorker`. For `update`, it reports `proved` with four paired blocks. The [reader](../../../Vive/Core/Native/ScalarC.lean) obtains the native translation unit, finds the worker by its selected C symbol and parses its entire definition. It compares the signature and the control flow against the Core procedure **before optimization**. Every outgoing edge has a paired block. A changed guard, destination or return status invalidates the certificate.

[Worker agreement](../../../../proofs/lean/ViveProofs/Renderer/Workers.lean) holds for every instruction fuel. A return gives the same status and live values. If the Reference execution is still running, the C worker is also running. In either case, the typed proof excludes modeled undefined operations. Start with the declared inputs initialized, and with distinct writable objects matching the logical slots. A slot may be read and updated in the same expression. This profile accepts checked integer operations, literal tables, scalar copies and moves, clears, jumps and status returns. The query identifies the first unsupported site or layout. The [C worker model](../../../Vive/C/Scalar/Worker/Body.lean) starts at the worker's entry jump. Its scope ends at the status return, before publication by the public wrapper.

### Prove a public call

From the repository root, run `./vive coverage core/tests/integration/integers/kernels.vive ranked`.
`renderedExport` covers the public function and its generated integer comparator.
The two inputs are read-only. `sourceFramed` covers the logical function and its result.
`value.cmp` reads both integer values directly and returns 0 for less, 1 for equal and 2 for greater.
For fixed-width integer keys, including `u8`, `ref.cmp` first reads both referents and uses the same arithmetic.
The same query for `smaller_word` proves `sourceFramed` for a generic comparison with two `val` inputs.
When the second input is smaller, `smaller` updates the first local copy before returning it.
Run the same coverage command with `matched` to check equality on `u8`.
`value.eq` succeeds exactly when the two integers are equal. The function then returns the matched byte.
If the bytes differ, `matched` refuses and leaves the caller’s output untouched. `ref.eq` writes 1 for equal and 0 for different.
The `sourceProgram` and `sourceEvaluation` checks follow the read of `left` after the equality test.
[Scalar allocation](../../../Vive/Core/SSA/Builder.lean) gives each restored key argument a fresh name on both exits, just as it does for the specialized call.
The compiler derives these comparisons and integer value hashes directly.
The [key worker proof](../../../../proofs/lean/ViveProofs/Libraries/IndexedSort/Keys/Integer.lean)
establishes both equality results and shows how adding the results of `right ≤ left` and `right < left` gives this rank in the declared signed or unsigned order.

For a word binary instruction that the compiler emits as one assignment, `Renderer.Words.Width.lowered` proves the emitted text parses with the selected operands and success label. This includes ordinary expressions, modular 32-bit computations, masks, constant shifts reduced modulo 64, and shifts whose dynamic count is proved below 32. At a reached site, `Width.Issued.step` derives the bounds used by the renderer from the selected worker plan. Given corresponding input bits and a writable destination of the selected width, it proves the exact next Reference frame and C store. A private 32-bit destination receives the low 32 bits of the Reference result. [Emission and step theorem](../../../../proofs/lean/ViveProofs/Renderer/Words/Width.lean) · [Bounds from the optimizer](../../../../proofs/lean/ViveProofs/Renderer/Words/Width/Bounds.lean)

A [literal branch](../../../bench/optimizer/literal-branches/branches.vive) can emit a single assignment using unsigned subtraction, a mask and xor. The [reader](../../../Vive/Compiler/Rendered/Literals.lean) reconstructs a select at the actual C label. Its [source proof](../../../Vive/Compiler/Optimization/Fusion.lean) follows the comparison, the selected assignment and any jump to the shared continuation. The other incoming edges still enter their original arms. The [C proof](../../../../proofs/lean/ViveProofs/Renderer/Words/Blend.lean) establishes the selected word for either comparison result.

The same coverage command reports `exports[0].proofs.renderedExport` for a concrete public scalar signature with one initial vacancy. For `update` the default external export has two inputs, four guard comparisons and four worker blocks. The first unsupported operation or ABI is reported when validation fails. The field concerns the selected Reference graph. Use the Lean reader below for the connection to the expanded source.

From `proofs/lean`, run `lake build ViveProofs.Exports` followed by `lake env lean checks/Exports.lean`. The example selects `update` from `kernels.vive` and emits `vive_update` through the group exporter. `Exports.certify selected {symbol := "vive_update"}` reads the public definition and the worker it calls from that translation unit. It checks the two signatures, operand order, domain tests, each worker block and the copy to the caller's pointer. [Example](../../../../proofs/lean/checks/Exports.lean) · [Export reader](../../../../proofs/lean/ViveProofs/Exports/Source.lean)

For this ABI, the caller passes C integers by value followed by one writable pointer with the result type. The proof quantifies over every tuple of values fitting the C carriers and every initial caller store. `Artifact.refuses_input` covers a failed refinement before the call. For values inside the declared domains, `Certified.source_iff` gives exactly the status and result bits of the expanded source on termination. On the `direct` path, `Artifact.agreement` compares the selected worker and C at every block budget. The `optimized` path checks the C against a typed reconstruction of the optimized graph, then proves that graph and the original have the same public observations. Their instruction counts can differ. On refusal the caller store retains every value. On success the output object receives the result and every other object retains its value. The proof derives distinct private worker storage from the parsed declarations. [Preflight](../../../../proofs/lean/ViveProofs/Exports/Preflight.lean) · [Call semantics](../../../../proofs/lean/ViveProofs/Exports/Call.lean)

The model treats the generated clone and inline attributes as preserving function meaning. Applying the result to machine code requires the platform to implement the specified C integer operations, headers and builtins, and the supplied pointer to designate a valid typed object. [C function reader](../../../Vive/C/Scalar/Function.lean) · [Wrapper reader](../../../Vive/C/Scalar/Adapter/Parser.lean) · [Input checks and publication](../../../Vive/C/Scalar/Adapter/Transfer.lean) · [Wrapper execution](../../../Vive/C/Scalar/Adapter.lean)

For several word results, the [tuple reader](../../../Vive/Compiler/ValueABI/Rendered.lean)
reads the public adapter to find its worker. If that worker combines a
literal branch with narrow arithmetic, the reader reconstructs the
conditional assignment and checks it against the original branch. The
[tuple example](../../../../proofs/lean/checks/ABI.lean) returns the low
32 bits of a sum and a separate range flag.

### Start at the source file

Run `./dev coverage surface/spec/examples/checked-division.vive quotient` from the repository root. The [source proof](../../../../proofs/lean/ViveProofs/Expressions/Reader.lean) certifies the mathematical evaluator against the selected worker. Division by zero refuses.

`renderedExport` compares the public C wrapper and the worker it calls to the selected procedure. Inspect the report for the target assumptions and [supported profiles](../../../../proofs/lean/ViveProofs/ABI/Tuple/Profiles.lean).

### Read a standalone word executable

For a public `main` with one vacant word result, `Exports.Executable.certifyFiles files` inspects the scalar driver issued by `nativeC FILE`. `Captured.emitted` traces the actual compiler result, and `Main.present` locates the complete driver, wrapper and worker in its rendered text. The caller supplies no inputs. The theorem constructs the driver's local result object and proves that each finite return initializes it before use on success. `Captured.answer_iff` relates the expanded source result to the exit code and data requested on stdout. A successful word produces exit code 0 and its decimal spelling followed by a newline. A refusal produces exit code 1 and an empty stream. Executing this request relies on the host's `PRIu64`, `printf` and stream delivery. [Executable proof](../../../../proofs/lean/ViveProofs/Exports/Executable.lean)

For a value module, pass the result of `Expressions.Document.certifyText text "main"` to `Executable.read doc.input doc.graph`. `Main.interpreter_iff` then starts with the lexical interpreter before physical planning. The client exercises the maximal 64-bit value and checked overflow. `nativeC --observe` and capability-bearing entries use the [service driver](../../../Vive/Compiler/ServiceC.lean). [Runnable client](../../../../proofs/lean/checks/Exports.lean)

### Inspect a scalar worker

For a literal table the reader parses the generated static array, converts every initializer to the declared C element type and compares the resulting elements with the Core words in order. At an in-bounds index, the worker replaces the index with the selected element. At an out-of-bounds index, it takes the refusal edge before evaluating the subscript. Try `./dev coverage core/std/sha512_rounds.vive sha512_constant`. The [regression](Rendered.lean) checks that changing the C bound from `<` to `<=` makes the one-past-end case undefined in the model and invalidates the certificate. [Table proof](../../../../proofs/lean/ViveProofs/Renderer/Workers/Tables.lean)

The word profile checks assignments, unsigned comparisons, addition, subtraction, multiplication, bitwise operations, masked shifts and three-way ordering. The `ebml_width` worker in [private-call-graph.vive](../../../spec/examples/private-call-graph.vive) repeatedly shifts a marker and increments the width until the source byte reaches that marker. Query the private worker with `./dev coverage core/spec/examples/private-call-graph.vive ebml_width`. Its [C expression proof](../../../../proofs/lean/ViveProofs/Renderer/Words/Algebra.lean) covers every 64-bit operand and the [worker proof](../../../../proofs/lean/ViveProofs/Renderer/Workers.lean) carries the result through loop iterations and the limit check.

When optimized control flow changes, `Vive.Compiler.Rendered.verify` reconstructs the occupancy masks of the selected worker, checks the optimizer's equivalence certificate, and validates the full C definition against that typed intermediate. `ViveProofs.Renderer.Optimization.source_to_c` and `c_to_source` transfer completed executions in both directions for ordinary Reference runs with typed inputs and matching initial C objects. They preserve the return status, public slots and Reference memory. Private slots and the fuel required for completion can change. `defined` proves the worker avoids modeled undefined operations for every fuel. The `last_chunk_start` exercise follows both return edges after elimination of two dead copies.

The worker checker identifies parameter slots by position and private slots by their declared `sN` names. It checks the C carrier at each read and write. This accommodates omitted locals and narrower storage for dead locals, as in `word_shift_left_exact`. `Workers.indexed` and `Aligned.enter` tie this logical mapping to the physical objects allocated at a call. The result relation covers every parameter and each private slot bound to a C object.

The `divmod` rule reads the two operands into initialized, immutable C locals before any result assignment. It proves that every dynamic zero divisor takes the refusal edge, literal zero always refuses, and a known nonzero divisor permits division without a test. A successful step writes the quotient followed by the remainder to their allocated cells. Each output may be omitted or may overlap an input. `bench/word-division/divide.vive` exercises reversed operand destinations, retained outputs on refusal, and literal divisors. Both procedures in the Surface `checked-division.vive` example require the optimizer proof and omit one result. Reversing the zero check in the actual C text fails certification and exposes undefined division in the model.

The `mulhi` rule reads `vv_word_product(x,y).hi` and projects bits 64…127 of the unsigned 128-bit product. In a worker without loop schedule candidates, the multiply after a successful overflow check can use the same product’s `.lo` field. The worker checker proves each projection separately, including the operands read at each use. `Header.Product.inspect` parses the struct layout, local declarations and returned initializer in the active helper from a supplied runtime header. `Renderer.Product.verified` proves that evaluating either implementation yields the Core high and low words for every pair of `uint64_t` arguments. The portable helper computes the high word from four 32-bit partial products and their carry. Unsigned multiplication gives the low word modulo 2⁶⁴. `Product.linked` identifies the parsed helper's fields with the values used in a worker. The target assumes the call resolves to this active definition, with unsigned 128-bit arithmetic in the wide profile. Try `./dev coverage core/std/owned_hash_map.vive hm_word_home`. [Header reader](../../../Vive/C/Scalar/Header/Product.lean) · [Reconstruction](../../../../proofs/lean/ViveProofs/Renderer/Product/Limbs.lean) · [Helper execution](../../../../proofs/lean/ViveProofs/Renderer/Product/Header.lean)

The [C literal reader](../../../../proofs/lean/ViveProofs/Renderer/Operands/Unsigned.lean) recognizes decimal constants with `u` or `U` suffixes and fixed `UINT32_C` constants. On the target with a 32-bit unsigned int, `4294967295u + 1u` wraps to zero and `4294967296u` uses the wider type. `Simple.suffixed` and `Simple.constant32` prove the reader’s expression and type from the rendered numeral in any local scope.

For a masked rotation, `Renderer.Rotation.selected_steps` identifies the five actual Reference instructions and every intermediate slot write from the compiler’s selector. The final value equals the lane calculation for either direction, any 64-bit value and count, and a width of 8, 16 or 32. It assumes occupied word operands and space for the intermediate slots. [Selected source sequence](../../../../proofs/lean/ViveProofs/Renderer/Rotation/Source.lean)

`Rotation.Result.agrees` proves the value of both branches of the C result expression from its initialized locals. When the effective right shift is within the lane width, the builtin and the portable shifts rotate the low bits and incorporate bits entering from above the lane. Otherwise the result comes from the wide shift. The proof includes C integer promotions, the final mask and the range of every shift count. The builtin is modeled by a circular bit permutation. [Result expression](../../../../proofs/lean/ViveProofs/Renderer/Rotation/Result.lean)

`Rotation.read` checks the emitted C statement at a PC under both optimization modes and both builtin availability choices. It matches the parsed declaration order, the guard, the four intermediate writes, both result branches and the fallback against the selected slots and jumps. `CapturedSite.steps` proves that the C block takes the five-instruction path exactly when its guard succeeds, for any answers to the compiler’s constant tests. Otherwise it takes the first shift. The resulting physical store includes each write at its chosen width. The proof requires equal initialized operands, enough logical slots and writable targets. The first target must have a distinct address from the complement and second targets. [Statement reader and simulation](../../../../proofs/lean/ViveProofs/Renderer/Rotation.lean)

For the paired instruction, `Renderer.Product.Emission.issued` starts at the production selector and proves that the emitted block reparses with the captured operands, immutable product initializer, two field assignments and final jump. `Issued.steps` relates two Reference instructions to this one C block. It reads the input words before either store and accounts for each destination’s selected 32- or 64-bit width. The result describes both writes in their physical order, including an output that reuses an input slot. [Paired statement proof](../../../../proofs/lean/ViveProofs/Renderer/Product/Emission.lean)

The `.paired` mode of `Rendered.Groups.verify` checks the actual aggregate initialization, both output assignments and the final jump in a fused product. It recovers the matched source instructions from `WordProducts.followedBy?`, which accepts either instruction order and allows the operands to swap. The C block snapshots the product before writing either field, including when its final destination overwrites an input. `Renderer.Product.simulates` pairs that block with two Reference transitions while ordinary labels take one. For every C budget `n`, the group therefore agrees with the typed graph at a budget in `[n,2n]`. The source and C completion theorems cover both modes. The worker coverage query first tries the single-step certificate. The paired replay follows a nested call at the last representable even product and at the first overflow, and rejects a misrouted high field. [Block checker](../../../Vive/Core/Native/ScalarC/Product.lean) · [Both instruction orders](../../../../proofs/lean/ViveProofs/Renderer/Product/Selection.lean) · [Group simulation](../../../../proofs/lean/ViveProofs/Renderer/Product/Group.lean)

The zero-count rule interprets `vv_clz64` and `vv_ctz64` by scanning bits from the requested end, with 64 as the count for zero. `BitCount.correct` equates these scans with the production Reference formulas. For a nonzero word, `BitCount.isolate` identifies the single set bit of `x & -x` at the first occupied low position. The worker reader checks literal counts and the helper name and operand in a dynamic count. [Bit scans](../../../Vive/BitCount/Scan.lean) · [Matched expressions](../../../../proofs/lean/ViveProofs/Renderer/Words/Formula.lean)

For scalar `ctz`, the emitter follows copies to the SSA definition of the input.
When a binary operation runs in 32 bits and the result fits, isolating the
low bit in that width lets the C compiler vectorize the calculation.
A loop parameter keeps the full word count, even if its upper bits are zero.
This keeps a serial bit scan short. Both forms return 64 on zero.

For `sar` at width 8, 16, 32 or 64, the C reader retains each helper's full identifier from the worker tokens. It finds the definition with that name in the same translation unit and parses both branches of its compiler directive. The native branch uses `memcpy` to reinterpret the low bits as a two's-complement integer and shifts it arithmetically. The portable branch shifts a nonnegative value and reconstructs a negative result from its complement. Lean proves each body computes signed division by `2^(count % width)` rounded down, including the minimum signed value. Casting that result to `uint64_t` gives the exact Reference word. Run `./dev coverage core/std/signed_arithmetic.vive word_sign_extend`. The target profile supplies the standard exact-width types, macros and `memcpy`, and resolves calls to the selected declarations. [Declaration reader](../../../Vive/C/Scalar/Header/SignedShift.lean) · [Call-site linkage](../../../../proofs/lean/ViveProofs/Renderer/Shift/Link.lean) · [Both helper bodies](../../../../proofs/lean/ViveProofs/Renderer/Shift/Helper.lean)

`Vive.C.Scalar.Header.Counters.inspect` checks the four active bit-count functions in `runtime/vive_words.h` or its preprocessed source. The portable proof interprets the loop test and both assignments. The count increases by one as the number of remaining zeros falls by one, so every nonzero word finishes in at most 64 tests. The builtin proof checks the zero guard and both narrow formulas, including the leading count of an isolated bit. Under LP64 it assumes the compiler's count builtins implement their documented scan on nonzero inputs. `Header.runtime_link` combines these definitions with the four selection helpers from the same header and proves equality of the whole helper interface. [Portable loop](../../../../proofs/lean/ViveProofs/Renderer/Header/CounterLoop.lean) · [Builtin expressions](../../../../proofs/lean/ViveProofs/Renderer/Header/CounterValues.lean) · [Linked header](../../../../proofs/lean/ViveProofs/Renderer/Header.lean)

The C checker also reads the 32-bit implementations of constant and variable word shifts, leading-zero counts and selections. It derives each required operand bound from a verified analysis of all incoming edges at the current instruction. The return after a nested call and a loop backedge both contribute to those bounds. A literal shift uses the count modulo 64. For a bounded 32-bit source, counts 32…63 produce zero, and smaller counts permit a C shift. A variable shift in 32 bits needs a count below 32. Query `./dev coverage core/std/word_byte_lanes.vive word_byte_matching_lane` to check both directions in one entry. Its two shifts follow counts in 0…64. [Bounds on reachable words](../../../Vive/Core/StoredWordBounds.lean) · [Narrow expression proofs](../../../../proofs/lean/ViveProofs/Renderer/Words/Narrow.lean)

The masked-word rule checks `(uint32_t)x & (uint32_t)y` when one operand is a literal fitting in 32 bits. Its result already has zero high bits. `LowBits.modular` proves the more general low-bit identity for addition, subtraction, multiplication and the bitwise operators. The cast is validated against the expression before its enclosing assignment. [Masked-word proof](../../../../proofs/lean/ViveProofs/Renderer/Words/LowBits.lean)

Run `./dev coverage core/std/bit_count.vive bits_count_ones32` to see which private word slots the C worker stores in `uint32_t` objects. The product in this popcount can exceed 32 bits. Its next consumer masks off the upper half, so truncating the product on assignment preserves the result. The proof reconstructs the selected slots from the emitted declarations, checks the demand for high bits at every instruction, and relates each reached C store to the projected Reference frame. It keeps all parameter values and the return status exact, including through the public wrapper. The full-width `bits_count_ones` reads the top byte of its product, and the reader rejects a C edit that truncates it. [Storage selection](../../../Vive/Core/Native/ScalarC/Low.lean) · [Step correspondence](../../../../proofs/lean/ViveProofs/Renderer/Low/Step.lean) · [Public parameters](../../../../proofs/lean/ViveProofs/Renderer/Body.lean)

A comparison in Core can correspond to a C block containing a single `goto`. The proof checks the destination against identical successors, identical operands, a comparison of certified intervals, or a comparison of an addend with the sum just computed. For the last case it inspects every incoming edge, checks that the two operand bounds exclude overflow, and relates the reference slots after the write. In the `sum_to` example, the loop increments `i` and omits its `i ≤ i+1` check in C. The input guard still routes `n = 21` to refusal. [Source](../../../../surface/spec/examples/sum.vive) · [Incoming edges](../../../../proofs/lean/ViveProofs/Renderer/Words/Branches.lean) · [Block execution](../../../../proofs/lean/ViveProofs/Renderer/Words/Step.lean)

A source selection reads its chosen arm. For an ordered comparison choosing between two [64-bit word fields](../source_forms/logical_calls/native_values.py), native C can use `?:` to read the chosen field. C evaluates both arms before calling `vv_select` or `vv_select32`. The latter returns a 32-bit value. The emitter can use it when the compared values and both alternatives fit in 32 bits. Frame typing and initialized inputs establish that both reads have defined values at every reached selection. The prefix and return theorems now take the same typing and initialization evidence as the agreement theorem. Selections recognized as extrema invoke `vv_word_min` or `vv_word_max`. The checker verifies the comparison and all operands against the actual emitted call.

`Vive.C.Scalar.Header.Selection.inspect` reads the four active function definitions from the supplied `runtime/vive_words.h` under a compiler profile, or from preprocessed source. `ViveProofs.Renderer.Header.linked_worker` proves that executing any complete worker with these parsed functions is identical to executing it with the specified helper contracts. `Header.select32_eval` proves that selecting a word and taking its low 32 bits matches execution of the parsed narrow helper. The header proofs cover the fallback and Clang implementations, including clipping one operand to `UINT16_MAX` for minimum and narrowing both operands for maximum. The proof works for every value of the compiler's constant-detection hint. It assumes the selected declarations are active in the surrounding preprocessor environment, the linkage resolves the calls to them, and the compiler implements the documented builtin semantics for the LP64 profile. The integration exercise checks the shipped header, uses both extrema in `bounds`, rejects a mutated lane minimum and swapped narrow alternatives, and demonstrates that an uninitialized unchosen arm makes the C call undefined. [Clang language extensions](https://clang.llvm.org/docs/LanguageExtensions.html), [GCC constant detection](https://gcc.gnu.org/onlinedocs/gcc/Other-Builtins.html)

`Vive.Compiler.Rendered.Groups.verify` follows pairs of source procedures and actual C call symbols through the emitted unit, including cycles. The [group validator](../../../Vive/Core/Native/ScalarC/Group.lean) checks parameter modes, exact argument positions, every live argument and both return continuations. Each reached C label takes one step, including a call which suspends its caller and a return which resumes it. The [call reader](../../../Vive/C/Scalar/Worker/Calls.lean) recovers arguments and return edges. The [C call model](../../../Vive/C/Scalar/Invocation.lean) gives each invocation private scalar storage. A separate writable object passed by pointer is accessible to the callee for the duration of the call and returns to its original address on either exit. This assumes synchronous execution without pointer escape or another observer of the object. Each C value argument must match a Core parameter whose value the existing retention checker proves unchanged throughout its call history.

`ViveProofs.Renderer.Groups.validated_result` gives fuel-by-fuel agreement between Reference and `Vive.C.Scalar.Program.invoke` for the typed graph and checked group of real definitions. Every published result slot is present. `Groups.source_to_c` and `Groups.c_to_source` transfer completed executions through graph optimization under the same input assumptions as a single worker. The proof includes finite recursive call depths and assumes the executable has space for the corresponding stack. The integration cases compute a reduced fraction through a GCD call, reject a changed C argument at that call, and propagate a recursively modified pointer argument back to its original cell.

When all callers supply the same word at one position, the emitter can turn a comparison in the callee into a direct jump. After an unsuccessful match, the reader proposes a graph with that jump only if the actual C label transfers to one of the original successors. The proposal uses the same physical frame representation as package selection. `SSA.physical_frame` proves that rebuilding this graph preserves the requested instructions and their operand slots exactly. The optimizer validator checks each constant argument at every reached call and verifies the chosen successor in the callee. `Workers.positions_iff` identifies the PCs checked in each worker as the intersection of reachable instructions in the reconstructed graph and labels in the parsed C. The entry and each successor required by a verified block must be in that set. The integration case exercises two callers with different modes and rejects a helper copied across the two generated units. [Comparison recovery](../../../Vive/Compiler/Rendered/Decisions.lean) · [Checking constant arguments](../../../Vive/Compiler/Optimization/Arguments.lean)

A nested leaf can use low words for its private slots. The call proof starts from the original arguments, carries the leaf's representation through each C block, and restores the suspended caller using the exact values of the returned formals. The same argument applies to groups with external providers. For `./dev coverage core/std/bfloat16.vive narrow`, the public worker calls `f32_bits_to_bf16_bits`, which uses three 32-bit locals while rounding the input and canonicalizing NaNs. The public wrapper publishes the exact Reference result. [Frame relation](../../../../proofs/lean/ViveProofs/Renderer/Groups/Storage.lean) · [Call and return](../../../../proofs/lean/ViveProofs/Renderer/Groups/States.lean)

The public result reader `Vive.Compiler.Rendered.readArtifact` accepts a single worker or a closed group. The wrapper runs with all definitions from the issued unit. Its earlier input, publication, lexical-source and executable theorems apply to both kinds of evidence. `ViveProofs.Renderer.Groups.unit_result` supplies the common agreement used at the call boundary. `Exports.Artifact.append` proves that appending more definitions preserves the result under the stated input carriers. The generated `main` executes with its complete list of definitions, including the driver. The [public replay](../../../../proofs/lean/checks/Exports.lean) covers a Surface call to the checked quotient on success and refusal, and the Core `literal-divmod` executable that combines a table call and decimal division.

For a synchronous word provider, `Vive.Core.Native.ScalarC.Hosted.inspect` locates the entire emitted adapter, validates its external symbol, ordered live inputs, distinct fresh staging cells and the copied outputs on each exit. `ViveProofs.Renderer.Hosted.requested` identifies the exact request. `Hosted.inspected` proves a response that writes the promised stages yields a defined C return matching the Reference provider commit. `Hosted.supplies` derives the graph optimizer's ownership contract from the declared word ABI and the host's output obligations. The host controls its own state and must terminate normally for each modeled response. Its implementation and surrounding declarations and linkage are trusted. The public replay exercises the emitted adapter and prototype in an explicitly authorized export of `bench/scalar-inputs/foreign.vive`, including a refusal with no stage, and detects a read of an unwritten stage on success.

`Vive.Compiler.Rendered.Hosted.verify` connects complete scalar callers to those adapters. The model uses the same host service for source and C. The service may choose either exit, may be nondeterministic, and may accumulate an external state such as a log. It reads the ordered word inputs and writes the stages promised on the chosen exit. Scalar arguments grant no access to managed heap objects. `Renderer.Hosted.source_to_c` and `c_to_source` transfer completed runs through optimization in both directions, with the same final host state, unchanged managed memory and corresponding public values. `defined` covers every C prefix under the host's write obligation. With a deterministic service, `status_iff` compares the source with the executable C model. The worker coverage query names the provider symbols and lists the assumptions for this conditional proof. Public emission still checks the declaring module's trust capability. The [writebacks replay](../../../bench/foreign/writebacks.vive) records both calls and checks the results of all four host status combinations, including repeated by-value inputs and different output stages on opposite exits.

`ViveProofs.Exports.Hosted.certify` checks the public scalar wrapper, every called worker and the matching external word prototypes in the actual product of a request. `Exports.Hosted.authorized` recovers the requested symbol and the declaring-module trust decision. For a deterministic synchronous service that initializes promised outputs, `source_iff` relates the expanded source to `Vive.C.Scalar.Foreign.runExport` on the emitted translation unit. Both have the same terminating status, result bits and final service state. `refuses_input` gives the original caller store and service state when an input fails the wrapper preflight. `publication` characterizes the single output write, and `defined` covers every block budget under the declared carrier and writable pointer assumptions. The provider prototype must be active in the compilation environment and resolved to the specified external implementation. The replay exercises an authorized caller and a nested forwarding call, checks the exact request on both provider exits, and detects a renamed provider prototype. [Public theorem](../../../../proofs/lean/ViveProofs/Exports/Hosted.lean), [C call semantics](../../../Vive/C/Scalar/Foreign/Export.lean)

`Vive.C.Scalar.Parser.parsePhysical` reads the physical control graph of the emitted C, including an infinite `for (;;)` with explicit transfers and a `continue` to its innermost header. Every read block terminates with a control transfer. The parser consumes unlabelled statements after transfers as unreachable, and admits the exact compiler unroll hint on the infinite loop. Its interpretation assumes the hint preserves C behavior. `Control.choose` can merge lap labels when it checks every physical block and its outgoing edges after renaming. A missing physical target stays unresolved. The canonical worker is the one matched against the Core graph. `ViveProofs.Renderer.Control.program` proves that every finite execution budget commutes with this projection on the entire C stack. `linked_iff` preserves all completed executions with a relational host. `Exports.Hosted.source_physical_iff` relates the expanded source directly to the public C execution with the original labels and a deterministic provider. The loop replay exercises the emitted `progress` function with a terminating mask and a resetting mask on both graphs, and rejects an early exit inserted at the lap latch. [Control reader](../../../Vive/C/Scalar/Worker/Parser.lean), [worker interpreter](../../../Vive/C/Scalar/Worker.lean), [projection](../../../Vive/C/Scalar/Worker/Labels.lean), [execution proofs](../../../../proofs/lean/ViveProofs/Renderer/Control.lean)

`ViveProofs.Exports.Target.certify` and `certifyHosted` accept the outcome of the C condition `defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)`. The ordinary exporter runs with the requested authorization. Each affected definition is parsed as a balanced tree of exact directives, source lines and optional alternate arms. `Renderer.Target.evaluates` proves selection agrees with the header preprocessor interpreter, and `active_unit` identifies the resulting unit for every macro environment with the specified condition. `Exports.Target.source_iff` and `hosted_iff` compare the source and public calls with the selected physical C labels. A certificate for one setting applies to builds with that setting. This model assumes the predefined macros describe the compiler's target, generated lines have their ordinary preprocessor meaning and the function attributes preserve semantics. At worker level, `Renderer.Target.closed_to_c`, `closed_to_source`, `hosted_to_c` and `hosted_to_source` transfer complete executions and their scalar observations. The public test selects the size branch in a nested loop. [Directive grammar](../../../Vive/C/Scalar/Target/Tree.lean), [reader](../../../Vive/C/Scalar/Target/Reader.lean), [public proof](../../../../proofs/lean/ViveProofs/Exports/Target.lean)

`Vive.Compiler.Rendered.Peeling` checks a single emitted unit under both outcomes of its optimization directive. It compares the ordinary body with the source and verifies each block in the fast body against that ordinary C. At a dynamic inner loop, the fast gate selects a peeled path when the unsigned index is below its limit by one or two. The checker validates the interval of remaining iterations at each copied label. It checks that the increment advances the index once, other writes preserve the two measured cells, and a pointer passed to a nested or external call cannot change those cells. The first latch retests the limit. The second latch has zero distance and may jump straight to the exit. `Renderer.Peeling.Driver.cost` associates every fast budget of `n` blocks with an ordinary budget between `n` and `2*n`, carrying the same host state and corresponding call frames. `runs_iff` gives terminating equivalence for a relational service. `closed_defined` and `hosted_defined` cover physical prefixes with the declared C storage types. `Exports.Peeling.source_iff` and `hosted_iff` apply to all macro environments and include public status, output and final service state. The public and worker coverage queries use this evidence when both branches validate. The replay checks the boundary around two iterations and rejects a changed guard that would omit the third lap. [Block validator](../../../Vive/C/Scalar/Peeling/Plan.lean), [execution proof](../../../../proofs/lean/ViveProofs/Renderer/Peeling/Execution.lean), [public theorem](../../../../proofs/lean/ViveProofs/Exports/Peeling.lean)

`Vive.Compiler.Rendered.Motion` checks loop-invariant calculations in an emitted compound statement. The reader follows the braces, declarations and labels, gives each private word its own cell, and executes the initializer where C declares it. The validator establishes that the initializer is defined, its operands retain their values across the relevant edges, and each reused word equals the expression in the ordinary loop. Calls may suspend the loop and receive either provider response. The proof tracks each borrowed cell through the nested invocation and preserves the private values in the suspended frame. The supported initializers use constants, modular arithmetic, bitwise operations and masked shifts on unsigned words. An arithmetic right shift uses the checked signed helper of its declared width. A full-width mask agrees with the ordinary narrowed mask when its literal fits in 32 bits. For a conditional, the checker proves that both arms are initialized before relating it to the eager word-selection helper. A backward analysis identifies the words needed before each label. Every incoming edge must preserve a required value or establish it through an assignment. Entry requirements are satisfied by initialized value parameters. For a chain of initializers, copying one cached word into an ordinary local establishes a second equation for that word. The validator uses this equation when the next cached expression refers to the earlier one. The model stores each private object in its own position for the duration of the invocation. The lexical reader checks scope, and the per-label proof requires the recorded value at each reached use. [Scope reader](../../../Vive/C/Scalar/Worker/Statements.lean) · [Initialization](../../../../proofs/lean/ViveProofs/Renderer/Motion/Batch.lean) · [Physical frame transfer](../../../../proofs/lean/ViveProofs/Renderer/Scope/Frames.lean)

`Renderer.Motion.system` matches each ordinary block with one or two hot blocks. The extra step initializes private values or transfers control. `Profiles.Driver.cost` relates every ordinary budget of `n` to a hot budget between `n` and `2*n` with the same host state. `Renderer.Motion.hosted_to_c` and `hosted_to_source` relate the original graph to the physical body selected by the compiler macros, projecting each result to the visible cells. `hosted_defined` covers each intermediate state, including entry to the hoisted region. `Exports.Motion.source_iff` and `hosted_iff` give the corresponding public status and output bits. The public replay checks the zero-trip path and repeated laps and rejects a jump that bypasses initialization. [Execution simulation](../../../../proofs/lean/ViveProofs/Renderer/Motion/Simulation.lean) · [Prefix safety](../../../../proofs/lean/ViveProofs/Renderer/Motion/Safety.lean) · [Public result](../../../../proofs/lean/ViveProofs/Exports/Motion.lean)

The affine reader derives the scale and offset of the ordinary C expression using the Core coefficient algebra. It accepts reordered products, sums, differences and masked shifts by a constant. The replay starts near the top of the word range, crosses a counter wrap and rejects an incorrect latch stride. An affine initializer records `scale * base + offset` in a private word. After the ordinary base increases by `step`, the equation for the existing private value uses `offset - scale * step`. At the latch the reader interprets `cache += delta` on the declared object. The new equation uses that adjusted offset plus the actual delta, and its match against the next header checks the stride. `Renderer.Motion.rebase_eval` uses the optimizer's linear recurrence theorem, including modular wraparound. `advanced` proves the complete latch update and preservation of the other live equations. [Recurrence](../../../../proofs/lean/ViveProofs/Renderer/Motion/Linear.lean) · [Update](../../../../proofs/lean/ViveProofs/Renderer/Motion/Advance.lean)

Each prepared worker supplies a candidate tuple for a context-specialized call. The optimizer checker validates the tuple against its reached callers and the retyped graph. A public request obtains its graph and context hints from one deferred lowering. For a staged external word provider, `Renderer.Hosted.commit_byValue` proves that a retained value on either exit comes from the original argument at that index. `supplies_values` combines this with the output initialization contract to justify constant propagation across provider calls. The provider supplies the same status and promised stages as in the ordinary hosted theorem. The public replay calls a provider with a constant, adds the retained value on success, and checks the original caller value on refusal. [Request](../../../Vive/Compiler/Rendered/Export.lean) · [Provider contract](../../../../proofs/lean/ViveProofs/Renderer/Hosted/Contract.lean)

A complete unit may contain both peeling and motion, including both layouts in one worker. `Motion.intermediate?` proposes a definition by selecting the ordinary motion regions and the short-trip peeling regions from the original preprocessor tree. `Combined.unit` splits the proof into two validated comparisons through a common list of intermediate definitions. Each side independently checks the actual parsed statements and foreign symbols. `Combined.linked_iff` composes the two execution relations for a stateful provider. The public replay exercises an affine loop followed by a nested loop with a short-trip gate in the same worker. [Intermediate proposal](../../../Vive/C/Scalar/Motion/Intermediate.lean) · [Composition](../../../../proofs/lean/ViveProofs/Renderer/Motion/Combined/Called.lean)
