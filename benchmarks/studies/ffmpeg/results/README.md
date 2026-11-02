# FFmpeg study results

The 27 Apple M5 Max studies cover 56 workloads and 280 timed processes. The 19 Intel Xeon Platinum 8573C studies cover 43 workloads and 186 timed processes. Each command first passed its stock observation. The recorded process clocks include launch, I/O and exit. The resident clients also record the operation inside AVCodec or AVFormat. The SDL cases retain individual presentation intervals.

The [qualification record](qualification.json) identifies each product, invocation, unit and median paired ratio. The [raw samples](samples.tsv) retain process and operation clocks, per-child peak RSS, output sizes and playback observations. Two alternating rounds are enough to reproduce a workload and inspect its output. Repeat a profile with more rounds before attributing a small timing difference.

The [public build record](public-recovery.json) covers 25 stock and checked build receipts and the 13 Linux product replays run from them. Two historical Core compilers were reconstructed and built from a public ancestor. Their exact Lean sources, declared inputs and runtime headers were checked against the original Git objects. The other two compiler revisions are public.

The [historical measurements](historical.json) retain selected summaries from 18 original review receipts. Each value includes its JSON path and its original case dimensions. These measurements describe their original corpus, providers and machine. The bounded suite results are recorded separately above.
