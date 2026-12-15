# Counted reads over two byte views

In [`prefix`](prefix.vive), each lap reads a little-endian field from `a` and a big-endian field from `b` at the same byte offset. The views may overlap. If the second read refuses, `last` holds the value just read from `a`. The sum and counter still describe the completed laps.

Run these commands from a built Core checkout.

```sh
lake exe vive loops bench/optimizer/strip-loops/prefix.vive observe --proc prefix --target c --json
lake exe vive coverage bench/optimizer/strip-loops/prefix.vive observe
```

The [ordered loop](../../../Vive/Core/Optimize/Loops/Ordered/Plan.lean) counts the laps through the inclusive limit. Its speed path checks that the exit counter cannot wrap and each field fits through the last lap. It executes the reads in source order. If a guard fails, execution resumes at the original header with the original checks. The C compiler chooses whether to vectorize the counted copy.

[Word demand](../../../Vive/Core/WordDemand.lean) permits a 32-bit sum because both exits discard its higher bits. On this example `renderedViews` and `renderedExport` cover the fast and fallback paths through the [modeled C worker](../../../../proofs/lean/ViveProofs/Renderer/Views/Iteration/Transition.lean) and public wrapper. The C compiler and host remain trusted.

If a reduction uses only some bytes of a field, the worker can load just those bytes. The stride and refusal check still use the original field width. The [worker proof](../../../../proofs/lean/ViveProofs/Renderer/Views/Group/Primitive.lean) also covers a narrower accumulator when its consumers need only the low word.

If no bit of a binary result is needed, the [word audit](../../../../proofs/lean/ViveProofs/Optimization/BitDemand/Transfer.lean) still requires the original and narrowed executions to agree on which operands are available. The [reader check](../../../../proofs/lean/checks/ViewC.lean) changes the stride, byte position and refusal test of a big-endian reduction separately. Each change invalidates the proof.

Run `python3 bench/optimizer/strip-loops/check.py --cc gcc-13 --cc clang-18` from a built Core checkout. Each of six layouts exercises 2,040 cases against the reference machine. The C runs also pass overlapping views backed by the same storage. Failed reads report the completed sum, counter and last successfully read operand. [Source](prefix.vive) · [Numerical oracle](check.py)
