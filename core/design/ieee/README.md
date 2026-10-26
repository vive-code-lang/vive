# Binary32 and binary64 scalar proposal

The low-level target needs two scalar types, `f32` and `f64`. A variable carries its precision through a call, return, aggregate or channel. Arithmetic requires operands of the same precision. Widening or narrowing is explicit. A compiled scalar occupies four or eight bytes respectively. The runnable proposal implements values, arithmetic and straight-line scalar procedures in Lean. Its emitter produces native C scalar locals. The shared Values compiler still uses its existing type catalog.

## Observable behavior

| Operation | What the program can observe |
| --- | --- |
| Bit transport and negation | Every stored bit survives a move, byte load/store or same-width bit interchange, including a signaling NaN. Negation flips just the sign bit. |
| Add, subtract, multiply, divide | One rounding to the result format, nearest with ties to even. Subnormals participate fully. Both zero signs and infinities follow the operation's rules. |
| Fused multiply-add | Compute the exact product and sum before one rounding. A multiply followed by an add retains both rounding points. |
| Precision and word conversions | Finite conversion rounds once. Conversion from an unsigned word observes all 64 input bits. A width-correct raw bit import does no numeric conversion. |
| Arithmetic NaN | The result is a quiet NaN. Its sign and payload are unspecified. The reference chooses one positive quiet NaN. An application requiring a stable serialized NaN can normalize explicitly. |
| Exceptions and the native environment | These scalar operations do not expose host sticky flags or traps. The native probe admits an identified target with nearest-even rounding, gradual underflow and masked exceptions. It rejects incompatible environments before doing arithmetic. |

In the proposed source interface, the width-specific raw buffer operations use the existing checked byte views. A `word` used as the raw bits of an `f32` must fit 32 bits or take the ordinary refusal edge. The corresponding `f64` operation accepts the full word. No ambient floating-point resource is part of safe scalar arithmetic. A compiler embedding or foreign routine must establish the promised thread-local environment on each participating OS thread and restore it across any native call that changes it. A scheduler yield must preserve or re-establish it on the destination thread. The standalone native probe checks its own process entry. An integrated compiler will need that boundary in its runtime. [IEEE 754-2019](https://standards.ieee.org/ieee/754/6210/) · [LLVM fast-math flags](https://llvm.org/docs/LangRef.html#fast-math-flags)

## Executable reference

The Lean evaluator decodes raw bits to a sign, integer significand and power-of-two scale. It aligns signed sums exactly, keeps products at full precision, and rounds integer quotients by testing the remainder against half a unit. Division retains its exact numerator and denominator until this rounding step. This makes an independent reference for native arithmetic. Lean also checks bit round trips for every input and the even/odd midpoint lemmas for every natural quotient. [Reference](Reference.lean) · [Proofs](Proofs.lean)

On x86-64, 29,944 fixed, stratified and uniformly sampled inputs agreed with Berkeley SoftFloat and the native C probe under that observable behavior. There were 3,002 reference and 63 native quiet-NaN bit differences relative to SoftFloat. The raw transport and sign-flip comparisons required exact bits. Both forced upward rounding and flush-to-zero were refused. The binary32 witness `(0x3f800400, 0x3f7ff800, 0xbf800000)` returned `0xb2800000` with FMA and `0x00000000` with a separate multiply and add. The hardware probe used Ubuntu Clang 18.1.3 on an Intel Xeon Platinum 8573C with MXCSR `0x1f80`. These are executable comparisons. The current Lean proofs cover the stated round-trip and midpoint properties. [Full counts](results-x86.json) · [Independent oracle](https://www.jhauser.us/arithmetic/SoftFloat-3/doc/SoftFloat.html)

The original sealed input and SoftFloat streams also ran on an Apple M5 Max with Apple Clang 21.0.0. All 29,944 results agreed under the same rule. The 212 raw differences were quiet arithmetic NaNs. The normal FPCR was zero, and the upward-rounding and flush-to-zero controls both refused. [Arm host and counts](results-arm64.json)

## Checked procedures

The prototype consumes the existing Values source parser, slot declarations, word literals and comparisons. Its input type catalog supplies the two scalar names internally. After parsing, every register carries its kind and every operand list carries its instruction signature. The region supports straight-line locals, unsigned word subtraction, ordinary comparison guards, the floating operations above, one initially vacant output, and both procedure exits. All inputs stay live on either exit. The output becomes visible only on success. Generic calls, aggregate storage, byte views and control-flow graphs still belong to shared Values integration. The C prototype takes raw words at entry and checks the calling thread's floating-point environment. It emits unboxed C locals of the declared precision and stages the output until success. [Elaborator](Source.lean) · [Indexed registers and evaluator](Scalar.lean) · [C emitter](Native.lean)

NaN payload choices belong to individual arithmetic operations. If a procedure reads an arithmetic result's bits twice, both reads see the same chosen payload. A later guard can also depend on those bits. The Lean theorem `eval_permitted` proves by induction that the canonical evaluator selects a permitted outcome for every checked region and input state, including refusal. This theorem covers the region evaluator. Native conformance is assessed by execution. [Compositional semantics](Outcomes.lean)

Two independently authored library sources exercise the interface. The FFmpeg resampling reductions keep the chosen binary32 addition tree, precision changes and explicit fusion. DefraDB's numeric projection converts actual unsigned or negative integer payloads once and transports a stored binary64 value exactly. The Rust visitor and the decoder's dispatch order belong to their respective libraries. [FFmpeg reductions](consumers/resample.vive) · [DefraDB Number projection](consumers/number.vive)

The Linux region run used the parser/IR from Core `c30d335e5ca4e7f3b86ab41df55239acfd7424c6`. The reference evaluator and generated C under Clang and GCC each ran 30,473 source invocations. The count includes the 29,944 frozen atomic cases, 512 FFmpeg compositions compared at their actual rounding points to SoftFloat, three Number smoke cases and 14 representation/refusal cases. Seven calls refused on each backend. The native caller's output sentinel survived every refusal. Eight malformed source programs were rejected and each native compiler refused upward rounding and flush-to-zero at the procedure boundary. Separate whole-application integration and performance require their own evidence. [Counts](results-regions-x86.json) · [Replay](check_regions.py)

## Replay

Build Berkeley SoftFloat at `497c81c1f5016dc6ef5b3219ece2f3c261d4d8f1` with its Linux x86-64 GCC makefile. The reference uses Lean 4.19.0. The harness writes its original inputs, all three raw output streams, commands and environment controls to the chosen work directory. The saved inputs and SoftFloat output also support a fresh native replay on another host. [Corpus and comparison](check.py) · [Native boundary and SoftFloat driver](driver.c)

```sh
make -C "$SOFTFLOAT/build/Linux-x86_64-GCC"
python3 core/design/ieee/check.py --lean "$LEAN/bin/lean" --softfloat "$SOFTFLOAT" --work "$WORK/scalar"
python3 core/design/ieee/replay_native.py --corpus "$WORK/scalar" --work "$WORK/native"
```

Build the ordinary Vive Core Lean modules first and pass that build's library directory. The procedure runner takes one procedure name plus its unsigned raw inputs per line. The `emit` mode writes C. Compile it with the strict flags in the replay harness and this directory on the C include path.

```sh
python3 core/design/ieee/build_regions.py --lean "$LEAN/bin/lean" --core-lib "$CORE/.lake/build/lib/lean" --work "$WORK/region" run core/design/ieee/consumers/number.vive
python3 core/design/ieee/check_regions.py --lean "$LEAN/bin/lean" --core-lib "$CORE/.lake/build/lib/lean" --corpus "$WORK/scalar" --work "$WORK/region-verification"
```
