# Integers and ranges

Use a range to say which values are legal. Add a width when an interface requires a particular representation. In the [update fixture](kernels.vive), both types accept values from −40 through 100, inclusive. A `Score` field occupies one byte and a `WideScore` field occupies four.

```vive
type Score = range<-40,100>
type WideScore = range<-40,100,i32>

fn update(x:Score, delta:Score) -> result:WideScore
  next = x + delta
  return WideScore(next)
```

## Observe a refused update

From the repository root, use the [Core toolchain](../../../README.md#try-it) to build the tools with `./dev build vive nativeC`. Then run the same entry twice.

<!-- vive:run -->
```sh
core/.lake/build/bin/vive run core/tests/integration/integers/kernels.vive update 34 -40
core/.lake/build/bin/vive run core/tests/integration/integers/kernels.vive update 100 1
```

```text
{"status":"ok","result":-6}
{"status":"err","result":null}
```

The addition produces a `Score`, so 101 takes the refusal edge before the conversion to `WideScore`. Both invocations of the interpreter exit successfully. The JSON status describes the program’s outcome.

The generated C entry takes two `int8_t` inputs and an `int32_t *` for the result. It validates the inputs before calling the worker. On refusal it returns `false` and preserves the caller’s result slot. With Clang installed, run `python3 core/tests/integration/integers/check.py` from the root after the build. The [runner](check.py) checks both calls against Reference and C, then passes an out-of-range input directly to C and checks that the output still holds its sentinel.

## Choose an operation

The fixed-width types are `u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64` and `i64`. Without an explicit width, the compiler chooses the smallest standard width that covers both endpoints, using a signed representation when the lower endpoint is negative.

| Operation | Result or refusal |
| --- | --- |
| `+`, `-`, `*` | Refuse if the result falls outside the legal domain. |
| Division and remainder | Refuse a zero divisor. Signed division truncates toward zero. For the signed minimum and −1, division refuses and remainder gives zero. |
| Checked shifts | Refuse a negative count, a count at least the bit width, or an out-of-domain result. Signed right shift extends the sign bit. |
| `+%`, `-%`, `*%` | Compute modulo the width. Wrapping and bitwise operations require an unrestricted result type. |
| `<<%`, `>>%` | Mask the shift count to the width. |

## Core instructions

Each opcode starts with `int.` and takes the destination first. A binary operand may be a literal of the selected representation. `word` supports unsigned Core operations and integer conversions in both directions. A full unsigned octet is the `u8` element type.

| Opcode after `int.` | Meaning |
| --- | --- |
| `set dst src` | Copy the same type or assign a literal that fits. |
| `cast dst src ?` | Preserve the mathematical value or refuse. |
| `bits dst src` | Convert modulo the destination width. A negative source sign-extends when widened. |
| `add`, `sub`, `mul`, `div`, `rem`, `neg`, `shift_left`, `shift_right` | Check the result and provide a refusal edge. |
| `wrap_add`, `wrap_sub`, `wrap_mul`, `and`, `or`, `xor`, `shl`, `shr` | Operate on fixed-width bits. |
| `eq`, `lt`, `le` | Compare equal-typed operands and produce a boolean. |

Reference checks operations on mathematical integers. Generated C uses overflow builtins and stages each result until its domain check succeeds. The fixture compares selected cases across these implementations. C lowering and the host compiler sit outside the scheduler theorem. See the [Core arithmetic contract](../../../spec/SPEC.md#physical-values-and-arithmetic).

## Check the rendered C statement

Run the statement reader on the [integer fixture](kernels.vive) from `core/`.

```sh
lake build Vive.Core.Native.ScalarC.Emission Vive.Core.Native.ScalarC
lake env lean --run tests/integration/integers/Rendered.lean
```

For each selected checked integer instruction, the reader invokes the ordinary emitter and parses its complete C statement, including the jumps. The [validation theorem](../../../../proofs/lean/ViveProofs/Renderer.lean) applies when the parsed code matches the required operations. Given a typed Core frame, corresponding input objects and a writable destination, executing the text in the scalar C model reaches the same successor as Reference. Refusal preserves the entire outer store. Success changes the destination, which can itself be an input. Preserving other live slots requires their addresses to be distinct from that destination. The [test](Rendered.lean) also changes the signed division guard and checks that the validator rejects the altered C.

The [parser](../../../Vive/C/Scalar/Parser.lean) consumes one statement fragment. Its [integer semantics](../../../Vive/C/Scalar/Values.lean) uses a 32-bit `int`, exact-width types, two’s-complement narrowing, arithmetic signed right shift and signed `__int128`. It applies integer promotions and usual arithmetic conversions, including to both result types of a conditional. Undefined arithmetic has no result. The [store semantics](../../../Vive/C/Scalar/Execution.lean) tracks initialized objects and gives block locals separate storage. The native overflow builtins write the converted result before returning their flag. [C11 draft, §§6.3.1, 6.5 and 6.8](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf), [GCC integer implementation](https://gcc.gnu.org/onlinedocs/gcc/Integers-implementation.html), [GCC overflow builtins](https://gcc.gnu.org/onlinedocs/gcc/Integer-Overflow-Builtins.html), [Clang checked arithmetic](https://clang.llvm.org/docs/LanguageExtensions.html#checked-arithmetic-builtins)

The C frontend’s interpretation of the admitted syntax and standard macros, pointer validity, `restrict`, and the target compiler and runtime are assumptions. The statement theorem stops at its outgoing label. The surrounding function, export adapter and optimized machine code have separate obligations.

## Check a complete rendered worker

From the repository root, query the refined addition and cast.

```sh
./dev coverage core/tests/integration/integers/kernels.vive update
```

Read `exports[0].proofs.renderedWorker`. For `update`, it reports `proved` with four paired blocks. The [reader](../../../Vive/Core/Native/ScalarC.lean) obtains the native translation unit, finds the worker by its selected C symbol and parses its entire definition. It compares the signature and the control flow against the Core procedure **before optimization**. Every outgoing edge has a paired block. A changed guard, destination or return status invalidates the certificate.

[Worker agreement](../../../../proofs/lean/ViveProofs/Renderer/Workers.lean) holds for every instruction fuel. A return gives the same status and live values. If the Reference execution is still running, the C worker is also running. In either case, the typed proof excludes modeled undefined operations. Start with the declared inputs initialized, and with distinct writable objects matching the logical slots. A slot may be read and updated in the same expression. This profile accepts checked integer operations, literal tables, scalar copies and moves, clears, jumps and status returns. The query identifies the first unsupported site or layout. The [C worker semantics](../../../Vive/C/Scalar/Worker.lean) starts at the worker's entry jump. Its scope ends at the status return, before publication by the public wrapper.

### Prove a public call

The same coverage command reports `exports[0].proofs.renderedExport` for a concrete public scalar signature with one initial vacancy. For `update` the default external export has two inputs, four guard comparisons and four worker blocks. The first unsupported operation or ABI is reported when validation fails. The field concerns the selected Reference graph. Use the Lean reader below for the connection to the expanded source.

From `proofs/lean`, run `lake build ViveProofs.Exports` followed by `lake env lean checks/Exports.lean`. The example selects `update` from `kernels.vive` and emits `vive_update` through the group exporter. `Exports.certify selected {symbol := "vive_update"}` reads the public definition and the worker it calls from that translation unit. It checks the two signatures, operand order, domain tests, each worker block and the copy to the caller's pointer. [Example](../../../../proofs/lean/checks/Exports.lean) · [Export reader](../../../../proofs/lean/ViveProofs/Exports/Source.lean)

For this ABI, the caller passes C integers by value followed by one writable pointer with the result type. The proof quantifies over every tuple of values fitting the C carriers and every initial caller store. `Artifact.refuses_input` covers a failed refinement before the call. For values inside the declared domains, `Certified.source_iff` gives exactly the status and result bits of the expanded source on termination. On the `direct` path, `Artifact.agreement` compares the selected worker and C at every block budget. The `optimized` path checks the C against a typed reconstruction of the optimized graph, then proves that graph and the original have the same public observations. Their instruction counts can differ. On refusal the caller store retains every value. On success the output object receives the result and every other object retains its value. The proof derives distinct private worker storage from the parsed declarations. [Preflight](../../../../proofs/lean/ViveProofs/Exports/Preflight.lean) · [Call semantics](../../../../proofs/lean/ViveProofs/Exports/Call.lean)

The model treats the generated clone and inline attributes as preserving function meaning. Applying the result to machine code requires the platform to implement the specified C integer operations, headers and builtins, and the supplied pointer to designate a valid typed object. [C function reader](../../../Vive/C/Scalar/Function.lean) · [Wrapper model](../../../Vive/C/Scalar/Adapter.lean)

### Start at the original brace source

`Exports.Document.certifyFiles files "quotient" {symbol := "vive_quotient"}` starts with the files captured by `Vive.Source.load`. `Document.certifyText` accepts a single module string. The source interpreter resolves function names and evaluates their lexical bodies before physical layout planning. `Document.files_iff` and `Document.text_iff` prove that the interpreter returns an answer exactly when the public C function returns the corresponding status and value, for every word tuple of the declared arity and every writable result object. The source and C budgets may differ. `Call.issued` identifies both C definitions in the product of compiling that same input and invoking the requested export. [Document call theorems](../../../../proofs/lean/ViveProofs/Exports/Document.lean)

`Exports.certifyText text "quotient" {symbol := "vive_quotient"}` reads the actual module text and issues its public C function. `TextCall.original` identifies its retained source with the body of the requested declaration. For any list of word arguments of the declared arity, `ValueCall.returns_iff` equates a finite evaluation of the lexical program with a C return carrying the same value or refusal. This includes the ordered calls and lexical branches recognized by the program reader. `ValueCall.continues_iff` relates the absence of a finite source result to a C worker that is running at every finite budget. [Lexical call theorems](../../../../proofs/lean/ViveProofs/Exports/Lexical.lean)

The example certifies both functions in the checked division module. For a straight-line word expression, call `p.value.expression` to obtain its mathematical evaluator. `ValueCall.total` proves termination with that evaluator's answer on all input words, including a zero divisor. The expression-level result uses both the lexical and the emitted C certificates. [Division source](../../../../surface/spec/examples/checked-division.vive) · [Runnable client](../../../../proofs/lean/checks/Exports.lean)

### Read a standalone word executable

For a public `main` with one vacant word result, `Exports.Executable.certifyFiles files` inspects the scalar driver issued by `nativeC FILE`. `Captured.emitted` traces the actual compiler result, and `Main.present` locates the complete driver, wrapper and worker in its rendered text. The caller supplies no inputs. The theorem constructs the driver's local result object and proves that each finite return initializes it before use on success. `Captured.answer_iff` relates the expanded source result to the exit code and data requested on stdout. A successful word produces exit code 0 and its decimal spelling followed by a newline. A refusal produces exit code 1 and an empty stream. Executing this request relies on the host's `PRIu64`, `printf` and stream delivery. [Executable proof](../../../../proofs/lean/ViveProofs/Exports/Executable.lean)

For a value module, pass the result of `Expressions.Document.certifyText text "main"` to `Executable.read doc.input doc.graph`. `Main.interpreter_iff` then starts with the lexical interpreter before physical planning. The client exercises the maximal 64-bit value and checked overflow. `nativeC --observe` and capability-bearing entries use the [service driver](../../../Vive/Compiler/ServiceC.lean). [Runnable client](../../../../proofs/lean/checks/Exports.lean)

### Inspect a scalar worker

For a literal table the reader parses the generated static array, converts every initializer to the declared C element type and compares the resulting elements with the Core words in order. At an in-bounds index, the worker replaces the index with the selected element. At an out-of-bounds index, it takes the refusal edge before evaluating the subscript. Try `./dev coverage core/std/sha512_rounds.vive sha512_constant`. The [regression](Rendered.lean) checks that changing the C bound from `<` to `<=` makes the one-past-end case undefined in the model and invalidates the certificate. [Table proof](../../../../proofs/lean/ViveProofs/Renderer/Workers/Tables.lean)

The word profile checks assignments, unsigned comparisons, addition, subtraction, multiplication, bitwise operations, masked shifts and three-way ordering. The `ebml_width` worker in [private-call-graph.vive](../../../spec/examples/private-call-graph.vive) repeatedly shifts a marker and increments the width until the source byte reaches that marker. Query the private worker with `./dev coverage core/spec/examples/private-call-graph.vive ebml_width`. Its [C expression proof](../../../../proofs/lean/ViveProofs/Renderer/Words/Algebra.lean) covers every 64-bit operand and the [worker proof](../../../../proofs/lean/ViveProofs/Renderer/Workers.lean) carries the result through loop iterations and the limit check.

When optimized control flow changes, `Vive.Compiler.Rendered.verify` reconstructs the occupancy masks of the selected worker, checks the optimizer's equivalence certificate, and validates the full C definition against that typed intermediate. `ViveProofs.Renderer.Optimization.source_to_c` and `c_to_source` transfer completed executions in both directions for ordinary Reference runs with typed inputs and matching initial C objects. They preserve the return status, public slots and Reference memory. Private slots and the fuel required for completion can change. `defined` proves the worker avoids modeled undefined operations for every fuel. The `last_chunk_start` exercise follows both return edges after elimination of two dead copies.

The worker checker identifies parameter slots by position and private slots by their declared `sN` names. It checks the C carrier at each read and write. This accommodates omitted locals and narrower storage for dead locals, as in `word_shift_left_exact`. `Workers.indexed` and `Aligned.enter` tie this logical mapping to the physical objects allocated at a call. The result relation covers every parameter and each private slot bound to a C object.

The `divmod` rule reads the two operands into initialized, immutable C locals before any result assignment. It proves that every dynamic zero divisor takes the refusal edge, literal zero always refuses, and a known nonzero divisor permits division without a test. A successful step writes the quotient followed by the remainder to their allocated cells. Each output may be omitted or may overlap an input. `bench/word-division/divide.vive` exercises reversed operand destinations, retained outputs on refusal, and literal divisors. Both procedures in the Surface `checked-division.vive` example require the optimizer proof and omit one result. Reversing the zero check in the actual C text fails certification and exposes undefined division in the model.

The zero-count rule interprets `vv_clz64` and `vv_ctz64` by scanning bits from the requested end, with 64 as the count for zero. `BitCount.correct` equates these scans with the production Reference formulas. For a nonzero word, `BitCount.isolate` identifies the single set bit of `x & -x` at the first occupied low position. The worker reader checks literal counts and the helper name and operand in a dynamic count. [Bit scans](../../../Vive/BitCount/Scan.lean) · [Matched expressions](../../../../proofs/lean/ViveProofs/Renderer/Words/Formula.lean)

`Vive.C.Scalar.Header.Counters.inspect` checks the three active bit-count functions in `runtime/vive_core.h` or its preprocessed source. The portable proof interprets the loop test and both assignments. The count increases by one as the number of remaining zeros falls by one, so every nonzero word finishes in at most 64 tests. The builtin proof checks the zero guard and the width adjustment for a 32-bit argument. Under LP64 it assumes the compiler's count builtins implement their documented scan on nonzero inputs. `Header.runtime_link` combines these definitions with the three selection helpers from the same header and proves equality of the whole helper interface. [Portable loop](../../../../proofs/lean/ViveProofs/Renderer/Header/CounterLoop.lean) · [Builtin expressions](../../../../proofs/lean/ViveProofs/Renderer/Header/CounterValues.lean) · [Linked header](../../../../proofs/lean/ViveProofs/Renderer/Header.lean)

The C checker also reads the 32-bit implementations of constant and variable word shifts, leading-zero counts and selections. It derives each required operand bound from a verified analysis of all incoming edges at the current instruction. The return after a nested call and a loop backedge both contribute to those bounds. A literal shift uses the count modulo 64. For a bounded 32-bit source, counts 32…63 produce zero, and smaller counts permit a C shift. A variable shift in 32 bits needs a count below 32. Query `./dev coverage core/std/word_byte_lanes.vive word_byte_matching_lane` to check both directions in one entry. Its two shifts follow counts in 0…64. [Bounds on reachable words](../../../Vive/Core/StoredWordBounds.lean) · [Narrow expression proofs](../../../../proofs/lean/ViveProofs/Renderer/Words/Narrow.lean)

The masked-word rule checks `(uint32_t)x & (uint32_t)y` when one operand is a literal fitting in 32 bits. Its result already has zero high bits. `LowBits.modular` proves the more general low-bit identity for addition, subtraction, multiplication and the bitwise operators. The cast is validated against the expression before its enclosing assignment. [Masked-word proof](../../../../proofs/lean/ViveProofs/Renderer/Words/LowBits.lean)

Run `./dev coverage core/std/bit_count.vive bits_count_ones32` to see which private word slots the C worker stores in `uint32_t` objects. The product in this popcount can exceed 32 bits. Its next consumer masks off the upper half, so truncating the product on assignment preserves the result. The proof reconstructs the selected slots from the emitted declarations, checks the demand for high bits at every instruction, and relates each reached C store to the projected Reference frame. It keeps all parameter values and the return status exact, including through the public wrapper. The full-width `bits_count_ones` reads the top byte of its product, and the reader rejects a C edit that truncates it. [Storage selection](../../../Vive/Core/Native/ScalarC/Low.lean) · [Step correspondence](../../../../proofs/lean/ViveProofs/Renderer/Low/Step.lean) · [Public parameters](../../../../proofs/lean/ViveProofs/Renderer/Body.lean)

A comparison in Core can correspond to a C block containing a single `goto`. The proof checks the destination against identical successors, identical operands, a comparison of certified intervals, or a comparison of an addend with the sum just computed. For the last case it inspects every incoming edge, checks that the two operand bounds exclude overflow, and relates the reference slots after the write. In the `sum_to` example, the loop increments `i` and omits its `i ≤ i+1` check in C. The input guard still routes `n = 21` to refusal. [Source](../../../../surface/spec/examples/sum.vive) · [Incoming edges](../../../../proofs/lean/ViveProofs/Renderer/Words/Branches.lean) · [Block execution](../../../../proofs/lean/ViveProofs/Renderer/Words/Step.lean)

A source selection reads its chosen arm. The C call to `vv_select` evaluates both arms before entering the helper. Frame typing and initialized inputs establish that both reads have defined values at every reached selection. The prefix and return theorems now take the same typing and initialization evidence as the agreement theorem. Selections recognized as extrema invoke `vv_word_min` or `vv_word_max`. The checker verifies the comparison and all operands against the actual emitted call.

`Vive.C.Scalar.Header.Selection.inspect` reads the three active function definitions from the supplied `runtime/vive_core.h` under a compiler profile, or from preprocessed source. `ViveProofs.Renderer.Header.linked_worker` proves that executing any complete worker with these parsed functions is identical to executing it with the specified helper contracts. This covers the fallback and Clang implementations, including clipping one operand to `UINT16_MAX` for minimum and narrowing both operands for maximum. The proof works for every value of the compiler's constant-detection hint. It assumes the selected declarations are active in the surrounding preprocessor environment, the linkage resolves the calls to them, and the compiler implements the documented builtin semantics for the LP64 profile. The integration exercise checks the shipped header, uses both extrema in `bounds`, rejects a mutated lane minimum, and demonstrates that an uninitialized unchosen arm makes the C call undefined. [Clang language extensions](https://clang.llvm.org/docs/LanguageExtensions.html), [GCC constant detection](https://gcc.gnu.org/onlinedocs/gcc/Other-Builtins.html)

`Vive.Compiler.Rendered.Groups.verify` follows pairs of source procedures and actual C call symbols through the emitted unit, including cycles. The [group validator](../../../Vive/Core/Native/ScalarC/Group.lean) checks parameter modes, exact argument positions, every live argument and both return continuations. Each reached C label takes one step, including a call which suspends its caller and a return which resumes it. The [C call model](../../../Vive/C/Scalar/Invocation.lean) gives each invocation private scalar storage. A separate writable object passed by pointer is accessible to the callee for the duration of the call and returns to its original address on either exit. This assumes synchronous execution without pointer escape or another observer of the object. Each C value argument must match a Core parameter whose value the existing retention checker proves unchanged throughout its call history.

`ViveProofs.Renderer.Groups.validated_result` gives fuel-by-fuel agreement between Reference and `Vive.C.Scalar.Program.invoke` for the typed graph and checked group of real definitions. Every published result slot is present. `Groups.source_to_c` and `Groups.c_to_source` transfer completed executions through graph optimization under the same input assumptions as a single worker. The proof includes finite recursive call depths and assumes the executable has space for the corresponding stack. The integration cases compute a reduced fraction through a GCD call, reject a changed C argument at that call, and propagate a recursively modified pointer argument back to its original cell.

The public result reader `Vive.Compiler.Rendered.readArtifact` accepts a single worker or a closed group. The wrapper runs with all definitions from the issued unit. Its earlier input, publication, lexical-source and executable theorems apply to both kinds of evidence. `ViveProofs.Renderer.Groups.unit_result` supplies the common agreement used at the call boundary. `Exports.Artifact.append` proves that appending more definitions preserves the result under the stated input carriers. The generated `main` executes with its complete list of definitions, including the driver. The [public replay](../../../../proofs/lean/checks/Exports.lean) covers a Surface call to the checked quotient on success and refusal, and the Core `literal-divmod` executable that combines a table call and decimal division.

For a synchronous word provider, `Vive.Core.Native.ScalarC.Hosted.inspect` locates the entire emitted adapter, validates its external symbol, ordered live inputs, distinct fresh staging cells and the copied outputs on each exit. `ViveProofs.Renderer.Hosted.requested` identifies the exact request. `Hosted.inspected` proves a response that writes the promised stages yields a defined C return matching the Reference provider commit. `Hosted.supplies` derives the graph optimizer's ownership contract from the declared word ABI and the host's output obligations. The host controls its own state and must terminate normally for each modeled response. Its implementation and surrounding declarations and linkage are trusted. The public replay exercises the emitted adapter and prototype in an explicitly authorized export of `bench/scalar-inputs/foreign.vive`, including a refusal with no stage, and detects a read of an unwritten stage on success.

`Vive.Compiler.Rendered.Hosted.verify` connects complete scalar callers to those adapters. The model uses the same host service for source and C. The service may choose either exit, may be nondeterministic, and may accumulate an external state such as a log. It reads the ordered word inputs and writes the stages promised on the chosen exit. Scalar arguments grant no access to managed heap objects. `Renderer.Hosted.source_to_c` and `c_to_source` transfer completed runs through optimization in both directions, with the same final host state, unchanged managed memory and corresponding public values. `defined` covers every C prefix under the host's write obligation. With a deterministic service, `status_iff` compares the source with the executable C model. The worker coverage query names the provider symbols and lists the assumptions for this conditional proof. Public emission still checks the declaring module's trust capability. The [writebacks replay](../../../bench/foreign/writebacks.vive) records both calls and checks the results of all four host status combinations, including repeated by-value inputs and different output stages on opposite exits.

`ViveProofs.Exports.Hosted.certify` checks the public scalar wrapper, every called worker and the matching external word prototypes in the actual product of a request. `Exports.Hosted.authorized` recovers the requested symbol and the declaring-module trust decision. For a deterministic synchronous service that initializes promised outputs, `source_iff` relates the expanded source to `Vive.C.Scalar.Foreign.runExport` on the emitted translation unit. Both have the same terminating status, result bits and final service state. `refuses_input` gives the original caller store and service state when an input fails the wrapper preflight. `publication` characterizes the single output write, and `defined` covers every block budget under the declared carrier and writable pointer assumptions. The provider prototype must be active in the compilation environment and resolved to the specified external implementation. The replay exercises an authorized caller and a nested forwarding call, checks the exact request on both provider exits, and detects a renamed provider prototype. [Public theorem](../../../../proofs/lean/ViveProofs/Exports/Hosted.lean), [C call semantics](../../../Vive/C/Scalar/Foreign/Export.lean)

`Vive.C.Scalar.Parser.parsePhysical` reads the physical control graph of the emitted C, including an infinite `for (;;)` with explicit transfers and a `continue` to its innermost header. Every read block terminates with a control transfer. The parser consumes unlabelled statements after transfers as unreachable, and admits the exact compiler unroll hint on the infinite loop. Its interpretation assumes the hint preserves C behavior. `Control.choose` can merge lap labels when it checks every physical block and its outgoing edges after renaming. A missing physical target stays unresolved. The canonical worker is the one matched against the Core graph. `ViveProofs.Renderer.Control.program` proves that every finite execution budget commutes with this projection on the entire C stack. `linked_iff` preserves all completed executions with a relational host. `Exports.Hosted.source_physical_iff` relates the expanded source directly to the public C execution with the original labels and a deterministic provider. The loop replay exercises the emitted `progress` function with a terminating mask and a resetting mask on both graphs, and rejects an early exit inserted at the lap latch. [Control reader](../../../Vive/C/Scalar/Worker.lean), [projection](../../../Vive/C/Scalar/Worker/Labels.lean), [execution proofs](../../../../proofs/lean/ViveProofs/Renderer/Control.lean)
