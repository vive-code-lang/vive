# Binary32 and binary64 in Vive Core

Values accepts `f32` and `f64` in locals, calls, returns, records, resources and generic storage. Its ordinary checker resolves every operand against the declared precision. The native emitter stores a four- or eight-byte bit pattern and uses the target's floating-point instructions for arithmetic. The public C entry accepts the existing word and borrowed-view forms. A library can convert there and keep typed floats throughout its implementation. [Checker](../../Vive/Values/Check.lean) · [Storage layout](../../Vive/Values/CLayout.lean) · [Native emitter](../../Vive/Values/Native.lean)

## Observable behavior

| Operation | What the program can observe |
| --- | --- |
| Bit transport and negation | Every stored bit survives a move, byte load/store or same-width bit interchange, including a signaling NaN. Negation flips just the sign bit. |
| Add, subtract, multiply, divide | One rounding to the result format, nearest with ties to even. Subnormals participate fully. Both zero signs and infinities follow the operation's rules. |
| Fused multiply-add | Compute the exact product and sum before one rounding. A multiply followed by an add retains both rounding points. |
| Precision and word conversions | Finite conversion rounds once. Conversion from an unsigned word observes all 64 input bits. A width-correct raw bit import does no numeric conversion. |
| Arithmetic NaN | The result is a quiet NaN. Its sign and payload are unspecified. The reference chooses one positive quiet NaN. An application requiring a stable serialized NaN can normalize explicitly. |
| Exceptions and the native environment | These scalar operations do not expose host sticky flags or traps. The native probe admits an identified target with nearest-even rounding, gradual underflow and masked exceptions. It rejects incompatible environments before doing arithmetic. |

`fp.sqrt dst src` computes a square root in the declared precision. It preserves signed zero and positive infinity. A negative nonzero input returns a quiet NaN. For a positive finite input, the reference scales the exact square to an integer, computes its floor root and compares the square of the midpoint between adjacent results. The native worker uses `sqrtf` or `sqrt` under the same floating-point entry check as addition. [Root and rounding proofs](../../Vive/IEEE/Sqrt.lean) · [Scale of the decoded operand](../../Vive/IEEE/SqrtBounds.lean) · [Checked programs](../../bench/ieee/sqrt.vive)

A `word` passed to `fp.from_bits` for `f32` must fit 32 bits. A wider word takes the ordinary refusal edge and preserves the old destination. `f64` accepts every word. The existing byte-view operations select the width and endianness. Type-directed arithmetic never inserts a precision change. The ordinary hash-key and borrowed-order bounds exclude floating fields used as keys. An application can define a stable key explicitly.

The native exporter checks the calling thread once, before the first source effect, if arithmetic is reachable. It accepts nearest-even rounding, gradual underflow and masked exceptions on the supported x86-64 and AArch64 profiles. A synchronous foreign call may change the thread's controls. The emitted caller saves and restores them across both outcomes before continuing. A bit-only export needs no floating environment. Host sticky flags fall outside the language's observable results. Suspending and resuming a foreign call on a different OS thread would require a separate scheduler boundary. [Native environment](../../runtime/ieee.h) · [IEEE 754-2019](https://standards.ieee.org/ieee/754/6210/) · [LLVM fast-math flags](https://llvm.org/docs/LangRef.html#fast-math-flags)

An x86 caller may already have an unmasked x87 exception pending. The entry reads the control word without waiting and refuses before delivering that exception or executing source effects. It preserves the caller's control settings and sticky exception flags. After a foreign callback, Core masks pending x87 exceptions before restoring the saved control word, retaining sticky exception flags. Intel leaves the x87 condition codes C0–C3 undefined after `FNSTCW` and `FNSTENV`. [Native regression](../../bench/ieee/pending-x87.c) · [Intel instruction reference](https://cdrdv2-public.intel.com/671110/325383-sdm-vol-2abcd.pdf)

## Ordinary machine and native tests

The source machine chooses one quiet NaN at each arithmetic instruction. A later bit read or branch sees that choice. Lean proves that a permitted scalar step preserves memory and every other slot, bit-only steps have one result, and an over-wide binary32 import preserves the complete frame. The deterministic reference supplies one allowed execution. Native instruction semantics, C compilation and the host thread controls remain trusted. [Arithmetic reference](../../Vive/IEEE.lean) · [Machine semantics and proofs](../../Vive/Values/ScalarReference.lean)

The ordinary machine and generated C under Clang 18 and GCC 13 each agreed with the independent SoftFloat corpus and library compositions on 30,473 calls. Each encountered seven checked refusals. The byte-view comparison covers 112 transfers or refusals per C compiler, including signaling NaNs, signed zero, endian selection and a one-byte-short destination. The aggregate test moves scalar patterns through generic vector storage and a linear resource. The native thread tests change rounding, enable flush-to-zero, or unmask an exception. A callback changes its host controls on success and refusal. [Machine comparison](check_shared.py) · [Byte views, resources and thread boundaries](../../bench/ieee/check.py)

## Executable reference

The Lean evaluator decodes raw bits to a sign, integer significand and power-of-two scale. It aligns signed sums exactly, keeps products at full precision, and rounds integer quotients by testing the remainder against half a unit. Division retains its exact numerator and denominator until this rounding step. This makes an independent reference for native arithmetic. Lean also checks bit round trips for every input and the even/odd midpoint lemmas for every natural quotient. [Reference](Reference.lean) · [Proofs](Proofs.lean)

On x86-64, 29,944 fixed, stratified and uniformly sampled inputs agreed with Berkeley SoftFloat and the native C probe under that observable behavior. There were 3,002 reference and 63 native quiet-NaN bit differences relative to SoftFloat. The raw transport and sign-flip comparisons required exact bits. Both forced upward rounding and flush-to-zero were refused. The binary32 witness `(0x3f800400, 0x3f7ff800, 0xbf800000)` returned `0xb2800000` with FMA and `0x00000000` with a separate multiply and add. The hardware probe used Ubuntu Clang 18.1.3 on an Intel Xeon Platinum 8573C with MXCSR `0x1f80`. These are executable comparisons. The current Lean proofs cover the stated round-trip and midpoint properties. [Full counts](results-x86.json) · [Independent oracle](https://www.jhauser.us/arithmetic/SoftFloat-3/doc/SoftFloat.html)

The original sealed input and SoftFloat streams also ran on an Apple M5 Max with Apple Clang 21.0.0. All 29,944 results agreed under the same rule. The 212 raw differences were quiet arithmetic NaNs. The normal FPCR was zero, and the upward-rounding and flush-to-zero controls both refused. [Arm host and counts](results-arm64.json)

## Checked procedures

The earlier straight-line prototype now reads the same Values parser, scalar type names, word literals and comparisons. After parsing, every register carries its kind and every operand list carries its instruction signature. The region supports straight-line locals, unsigned word subtraction, ordinary comparison guards, the floating operations above, one initially vacant output, and both procedure exits. All inputs stay live on either exit. The output becomes visible only on success. The ordinary machine above handles calls, aggregate storage, byte views and control-flow graphs. The C prototype takes raw words at entry and checks the calling thread's floating-point environment. It emits unboxed C locals of the declared precision and stages the output until success. [Elaborator](Source.lean) · [Indexed registers and evaluator](Scalar.lean) · [C emitter](Native.lean)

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

Run the ordinary compiler, machine and native boundary checks from the repository root. The boundary runner expects the native host's C compiler, pthreads and math library.

```sh
python3 core/design/ieee/check_shared.py --lean "$LEAN/bin/lean" --core "$CORE" --corpus "$WORK/scalar" --work "$WORK/ordinary"
python3 core/bench/ieee/check.py --lean "$LEAN/bin/lean" --work "$WORK/boundary"
```
