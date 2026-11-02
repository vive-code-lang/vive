# Warmed byte-order fields

The original caller compares two three-byte-offset views at lengths 0, 7, 8, 16, 32, 36, 40, 64, 128, 256, 1,138, 1,470 and 8,192. Nonempty inputs cover equality, first, middle or last mismatches, and a shorter right prefix. It warms each input, marks 32 checked calls, then verifies every order outside the mark.

~~~sh
./benchmarks/bench study stdlib-byte-order-warmed-fields --events regrade
./benchmarks/bench study stdlib-byte-order-warmed-fields --original --artifacts /tmp/byte-order-history
./benchmarks/bench study stdlib-byte-order-warmed-fields --frozen --original --artifacts /tmp/byte-order-frozen
./benchmarks/bench study stdlib-byte-order-warmed-fields --frozen --events prepare-clock
./benchmarks/bench study stdlib-byte-order-warmed-fields --frozen --events elapsed --blocks 16 --seed 20261102
~~~

The default measures one forward pass of the selected Vive and Rust actors. `--original` runs held Vive, Rust, Clang++ and selected Vive in both original process orders. `--frozen` runs the pre- and post-unification Core exports with the same Rust and Clang++ controls. `--artifacts` keeps the individual dumps, PIDs, child outputs and checked orders. The optional elapsed carrier changes only the two timing gates around each group of 32 calls.

The 488 named dumps record guest instructions between the client requests. Each of the eight process-termination dumps holds the residual instructions following the last explicit dump. The original raw Callgrind `summary` and `totals` fields are preserved separately. The compiler exports use the same source-backed issuer recipes as the Regolith study. [Compiler source and control setup](../../defradb/regolith_order/README.md)

The original 1,138- and 1,470-byte histories are sensitive to stack placement inside libc. The runner uses a fixed guest environment with 16 padding bytes. A controlled zero-byte run of the same linked program changes five named counts per applicable role and order. Use `--stack-padding 0` to repeat that comparison.
