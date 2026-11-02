# Cached-key sorting on a protected suffix

The original owning client fills 4,096 or 65,536 tagged words, protects the prefix through `cut` and stable-sorts the suffix by its cached key. The client checks the complete result against an independent ordering and emits the original digest. The eight source treatments include indirect, direct, shared, dense, adaptive word, generic and radix implementations. Their 28 inputs and two original actors produced 448 marked instruction counts. Each reproduced exactly. [Original source roles and observations](history.json.gz) · [Source recipes](source/revisions.json.gz)

```sh
./benchmarks/bench study stdlib-cached-suffix-source-marks
./benchmarks/bench study stdlib-cached-suffix-source-marks -- --full
./benchmarks/bench study stdlib-cached-suffix-source-marks -- --shipping --full
```

The ordinary command uses the shared and word-radix treatments at 4,096 words with a protected prefix of 2,048. Its four checked and Rust marks took 0.947 seconds on a prepared Xeon 8573C. For one original child, select `--stages shared-cached-cost --case 8 --roles vive`. The full shipping panel adds a Clang++ control and issues the same checked source under both Core revisions.

The recorded `issuer_source` is the issued provider checkout. For the three adaptive/radix treatments, the public issuer reproduced all nine generated C units and eight compiled text sections, whereas the compiler from the provider checkout reproduced five units and four sections. Across the eight selected builds, all 72 C units and all 64 text sections matched their recovered originals. The Rust compiler is 1.88.0, and each direct ELF launch preserves the original `argv[0]` length. [Build and object observations](qualification-linux.json)

Twenty-four shipping inputs had identical before/after instruction counts. The other four used up to 2.37% fewer instructions after unification. Across all 28 inputs, after/Rust ranged from 0.201 to 0.744 and after/Clang++ from 0.085 to 1.183. The elapsed source-treatment clocks and the cache-event profiles have their own receivers. [All marked counts](measurements-linux.json.gz) · [Ordering costs, #147](https://github.com/vive-code-lang/vive/issues/147) · [Elapsed clocks](../cached_key_sort/README.md) · [Cache and branch events](../cached_key_locality/README.md)
