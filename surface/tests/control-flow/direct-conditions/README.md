# Direct statement conditions

With `word` operands, `if a < b` and `while a < b` branch on the comparison directly. Producing a Boolean value, storing it and testing it again would add a join. This lowering still evaluates the operands once in source order, so a trap in the left operand prevents effects in the right operand. A comparison used as a value must still produce its Boolean result. [Contract](CONTRACT.md) · [Typed example](typed.vive) · [Original source](source.vive) · [Evaluation rules](../../../spec/SPEC.md#vc-002)

From the repository root after `./dev build`, check the six branch instructions on word operands, then replay the 35 original histories with the declared integer domains. They cover six comparisons, zero and maximum loop endpoints, partial writes, traps and propagation of `Err(0)`. The typed Reference reader rejects `n = 256` for `walk` before the call because `N` ends at 255. The other 34 cases compare the status, typed result and edited bytes. [Compiler tests](../../component/test_direct_conditions.py) · [Expected histories](CASES.json)

```sh
python3 -m unittest surface.tests.component.test_direct_conditions
```

The original run used base `30936c3df` plus captured compiler and test files. It produced 70 Reference and 140 native observations with both lowering strategies and GCC O0/O3. Across 20 emitted Core files the generated text decreased from 18,078 to 15,784 bytes. A separate application measurement recorded a roughly 17% slowdown at 64/4096. [Runtime evidence](EVIDENCE.md) · [Original replay and corrected shape assertion](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/control-flow/direct-conditions/README.md) · [Application measurements](../../../../benchmarks/results/2026-11-13-surface-backpointer/DIRECT-CONDITIONS.md)
