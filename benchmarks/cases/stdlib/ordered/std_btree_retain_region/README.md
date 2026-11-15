# Resident ordered retain

From the repository root, run `./benchmarks/bench check btree-retain-region-map-half` to check this workload or `./benchmarks/bench run btree-retain-region-map-half` to time it. Maintained shapes: `btree-retain-region-map-half`. Additional catalog shapes are selectable by explicit name; use `./benchmarks/bench list '*'` to find them.

Each call constructs an ascending tree of 1,024 distinct keys. The measured operation keeps every rank, removes every rank or removes alternating ranks. A map also updates each value with its visit position. The removed items and all surviving entries contribute to the checked result. The timer brackets only the retain traversal. Construction and draining occur outside it.

The Clang++ and Rust arms call the original map/set clients. The checked source builder brackets the same worker call and uses the shared collection timer. The full historical studies retain the original 65,536-key inputs, source treatments and two link layouts. [Historical ordered-retain and stable-sort studies](../../../../coverage/stdlib-stable-retain-clock.json)
