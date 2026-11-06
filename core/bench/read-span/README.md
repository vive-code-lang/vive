# Read-only word spans

The [Vive example](../../examples/read-span.vive) passes a word span through two ordinary calls. The first word selects another element of the same span. Run `python3 bench/read-span/check.py` from `core/` after `lake build`. The test compares reference and native results on valid and invalid inputs, faults and allocator refusal. It checks that the caller releases its original allocation exactly once.

## Public word-span entries

The Rust binding from `nativeC bind-rust` also accepts live word spans as borrowed Rust `&[u64]` inputs. A checked element read preserves the source’s success and refusal edges. Run `python3 bench/read-span/host/rust.py` from `core/` for subrange, maximal-index and short-read recovery cases.

A live `span` formal accepts a `const uint64_t *` and a `size_t` element count. The host keeps the words initialized, readable and alive throughout the synchronous call. Multiple readers may share storage. Each writable byte view and each aligned, writable result word must be disjoint from every nonempty word span. The wrapper checks the count-to-byte conversion, nonempty input alignment, representable address ranges and conflicting overlaps before executing the body. An empty span may use a null pointer.

The borrowed descriptor points into the supplied memory. Passing it to nested procedures creates no owner or copy. Scalar results publish only on success. Writes to a separate mutable byte argument survive an ordinary refusal or a later fault. The interpreter accepts a `Subarray UInt64` and uses its own start and count for indexing. The byte-range proofs apply to 64-bit addresses and extents. The caller supplies live memory for every range.

To export the standard library’s existing lower bound, run `lake exe nativeC export std/search.vive lower_bound vive_lower_bound` from `core/`. Its C signature is `bool vive_lower_bound(const uint64_t *words, size_t count, uint64_t key, uint64_t *position)`.

```sh
lake env lean --run bench/read-span/host/Reference.lean
CC=clang python3 bench/read-span/host/check.py
CC=gcc python3 bench/read-span/host/check.py --sanitize
```

[Source examples](host/entries.vive) · [Physical boundary and standard search tests](host/check.c) · [Word extent and alias proofs](../../Vive/Core/ByteRanges.lean)

## Generated code for the lookup

At `d16b97c` the Vive helper, C++ `std::span<const uint64_t>`, and a Rust slice compiled to the **same 26 instruction bytes** on Linux x86-64-v3. The code checks for an empty input before loading the selector, compares the selector with the length, and copies the selected word to the output on success. Eight calls per implementation exercised empty, in-range and out-of-range inputs, including `UINT64_MAX`. The output word retained its old value on failure. [Vive wrapper](codegen/lookup.c) · [C++](codegen/lookup.cpp) · [Rust](codegen/lookup.rs)

This measures the internal lookup body. The C wrapper exposes the generated private helper for this experiment. All three functions receive the same pointer, length and output address. At that revision the supported Vive entry point took scalar words. Owner construction, cleanup, the outer calls and elapsed time are outside this comparison.

Reproduce from `core/` on Linux with Clang and Clang++ 18.1.3, rustc 1.88.0 (LLVM 20.1.5), and GNU binutils.

```sh
out=$(mktemp -d)
lake exe nativeC export examples/read-span.vive query vive_query > "$out/generated.c"
clang-18 -std=c11 -O3 -march=x86-64-v3 -fPIC -ffunction-sections \
  -Iruntime -I"$out" -c bench/read-span/codegen/lookup.c -o "$out/vive.o"
clang++-18 -std=c++20 -O3 -march=x86-64-v3 -fPIC -ffunction-sections \
  -c bench/read-span/codegen/lookup.cpp -o "$out/cpp.o"
rustc --crate-type=lib --emit=obj -Copt-level=3 -Ctarget-cpu=x86-64-v3 \
  -Cpanic=abort -Crelocation-model=pic bench/read-span/codegen/lookup.rs -o "$out/rust.o"
for lang in vive cpp rust; do
  nm --print-size --radix=d "$out/$lang.o" | grep ' T lookup$'
  objcopy --dump-section ".text.lookup=$out/$lang.bytes" "$out/$lang.o"
done
cmp "$out/vive.bytes" "$out/cpp.bytes"
cmp "$out/vive.bytes" "$out/rust.bytes"
objdump -d -M intel --disassemble=lookup "$out/vive.o"
```

[Measured host entry costs and DefraDB node observations](HOST.md)

[Measured cost of host range checks](RANGES.md)
