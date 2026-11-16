# Logical Surface production migration

Source revision `e728efd96` contains the migrated procedures. The comparison uses the [previously qualified production workers](../2026-11-16-production-frame-lift/README.md) as its native baseline. The source metric uses the reconstructed Core corpus and the pinned exclusions in the [syntax budget](../../../surface/design/token-syntax/README.md).

The checker accepted all 682 roots, with providers supplied for the two transfer experiments. The 79 frozen cursor and decoder histories produced the expected 221 reference and 442 native observations through receiving callers. Encoding all 65,536 PCM inputs and decoding all 256 input bytes matched the prior implementation for each G.711 law. The 25 image probes matched on 52,200 paired input and logical-length observations.

The 117 native workload shapes passed correctness on both Apple M5 Max and Xeon Platinum 8573C. Median migrated/baseline runtime ratios across workloads were 1.0011 on M5 and 1.0000 on Xeon. Three changed workers had slower intervals in the initial eight-block run. Longer paired repeats gave 0.981 [0.964, 1.010] for the M5 singleton hash set, 0.997 [0.983, 1.022] for the Xeon dispersed hash policy and 1.016 [0.991, 1.034] for the Xeon reserved hash map. The suite covers 36 worker exports. It cannot establish runtime parity for every procedure in the corpus.

The B-tree file takes 76.0 ms to check on M5 versus 59.2 ms in Core in 12 interleaved fresh processes. QOI C export takes 45.6 versus 41.6 ms, and uvarint C export takes 33.2 versus 34.2 ms. These are compiler timings. The native comparison times the generated workers.

Run `python3 scripts/artifacts.py restore logical-surface-20261116 --from release` to restore the paired runtime observations, prepared C, correctness controls, timing repeats and token counts by file. Extract `prepared-workers.tar.gz`, then run `./benchmarks/bench run '*' --prepared release --out /tmp/vive-logical-run` and `./benchmarks/bench check '*' --built /tmp/vive-logical-run` from the repository. The recordings retain the compiler binary and runner revision labels used before the migration commits were assembled.
