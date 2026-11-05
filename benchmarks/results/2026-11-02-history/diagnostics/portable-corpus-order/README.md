# Seeded WavPack and DocID operands

At suite revision `2111e6828`, the WavPack and DocID drivers passed the same `mt19937_64` engine to two different standard-library implementations of `std::shuffle`. Darwin libc++ and Linux libstdc++ produced different orders from the same seed. All four arms on a given host still received the same inputs.

For seed 20261102, the M5 driver started WavPack at bit 325 of the 136-byte tape. The Xeon driver started at bit 332 of the 200-byte tape. Their one-call witnesses were 51,630,450,084 and 51,641,197,592. The first early DocID comparison returned 2 on M5 and 0 on Xeon, producing witnesses 4 and 0. Equal and late DocIDs had identical witnesses even though 120 and 122 of their 128 operand pairs appeared in different positions.

The drivers now use the same descending Fisher–Yates permutation with rejection sampling. At seeds 20261102 and 7112026, all 920 positions matched byte for byte across hosts. At 20261102 the repaired one-call witnesses were 51,778,635,782 for WavPack and 4, 2 and 4 for early, equal and late DocIDs. All 64 timed blocks across the four cases and two seeds agreed across four arms on both hosts at matched call counts.

The readback contains the complete payloads, operand tuples, old per-host orders, common corrected orders and matched block witnesses. Indices are zero-based. [Read the compressed observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/portable-corpus-order/inputs.json.gz).

To capture the operand tuples again, pass a directory produced by `benchmarks/bench check` for the four cases. The observer calls the real Clang++ baseline through the existing driver's ABI and records the measured traversal after its validation and warmup. Use its output for functional inspection.

```sh
python3 -I -S -B benchmarks/results/2026-11-02-history/diagnostics/portable-corpus-order/capture.py \
    /tmp/vive-corpus/checked /tmp/vive-corpus/observed --cc clang
```

The standing comparison uses the M5 call counts, block seeds and arm orders on both machines. All 64 block witnesses match. [M5 seed A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/portable-corpus-order/clocks/m5-a.json.gz) · [M5 seed B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/portable-corpus-order/clocks/m5-b.json.gz) · [Xeon seed A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/portable-corpus-order/clocks/xeon-matched-a.json.gz) · [Xeon seed B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/portable-corpus-order/clocks/xeon-matched-b.json.gz).

The ordinary Xeon command also ran both seeds using its own per-case calibration. The matched Xeon clock recorded zero busy ticks on sibling CPU 85 and 34/36 idle ticks. The ordinary Xeon clock recorded zero busy ticks on sibling CPU 73 and 30/31 idle ticks. [Ordinary Xeon seed A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/portable-corpus-order/clocks/xeon-ordinary-a.json.gz) · [Ordinary Xeon seed B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/portable-corpus-order/clocks/xeon-ordinary-b.json.gz).
