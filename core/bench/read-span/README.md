# Read-only word spans

The [Vive example](../../examples/read-span.vive) passes a word span through two ordinary calls. The first word selects another element of the same span. Run `python3 bench/read-span/check.py` from `core/` after `lake build`. The test compares reference and native results on valid and invalid inputs, faults and allocator refusal. It checks that the caller releases its original allocation exactly once.

## Generated code for the lookup

At `d16b97c` the Vive helper, C++ `std::span<const uint64_t>`, and a Rust slice compiled to the **same 26 instruction bytes** on Linux x86-64-v3. The code checks for an empty input before loading the selector, compares the selector with the length, and copies the selected word to the output on success. Eight calls per implementation exercised empty, in-range and out-of-range inputs, including `UINT64_MAX`. The output word retained its old value on failure. [Vive wrapper](codegen/lookup.c) · [C++](codegen/lookup.cpp) · [Rust](codegen/lookup.rs)

This measures the internal lookup body. The C wrapper exposes the generated private helper for this experiment. All three functions receive the same pointer, length and output address. The supported Vive entry point still takes scalar words. Owner construction, cleanup, the outer calls and elapsed time are outside this comparison.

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
