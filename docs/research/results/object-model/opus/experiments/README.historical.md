> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# Experiments index (independently authored for this study)

Tool versions: `env/versions.txt`. Every experiment directory has `src/` (sources), `run*.sh` (exact commands), `raw/`
(raw outputs, logs, asm/IR text), literal expected answers written before running (`EXPECTED*.txt` where applicable) and
`RESULTS.md` (observations, then interpretation, with misses recorded). Compiled artifacts were written to `../build/` and deleted at
the end of the study; raw text evidence is retained here.

| id | question | key observation |
|---|---|---|
| E1 `e1_rust_crosscrate` | Rust cross-crate generics/inline/LTO/ABI | generics & small leaves optimize across crates; dependency incremental/O0 blocks plain leaves; fat LTO turns `&u64,&u64` into `leaq (%rdi,%rsi)` (ArgumentPromotion after internalization); MIR-deduced `readonly` crosses metadata, LLVM-inferred facts do not |
| E2 `e2_cpp_boundaries` | C++ const-ref across same-unit/opaque/indirect/foreign/dynamic/LTO | by-value promotion needs all callers known: clang O3 only (O2 keeps pointers), GCC IPA-SRA blocked by ICF; GCC honours ELF interposition; address-taken function keeps its ABI under LTO |
| E3 `e3_counterexamples` | when const& ≠ by-value | identity, alias+mutation, `mutable`, callback reentrancy, result-slot aliasing, dangling temporary (ASan miss at -O1 recorded), coroutine borrow (ASan hit); Rust rejections E0502/E0515/E0597; `&Cell` loses `noalias` |
| E4 `e4_targets` | target ABI differences | 16 B struct: registers on x86-64/AArch64/RISC-V, memory on wasm32 (clang); 24 B: byval on SysV, caller-copy pointer elsewhere; Rust ABI uniform |
| E5 `e5_llvm_capture_lattice` | inferred pointer-param lattice; value of declared non-escape | `captures(none)` < `address_is_null` < `address` < `ret:` < escape; `noescape` declaration let the caller drop a store and a reload (after a non-discriminating first design) |
| E6 `e6_go_escape` | inferred escape facts across packages | Go exports per-param escape tags; body-only edit moved a caller's local to heap in another package and changed export data; link/run blocked by local GOROOT defect (recorded) |
| E7 `e7_rust_generic_sharing` | generic instance duplication | O3 without LTO: 2 copies of the same instance; O0/Os/LTO: 1; `inline(never)` generics always reused (source-explained after a surprising first run) |
| E8 `e8_flow_sensitive_address` | address-taken cost is flow-sensitive | accumulator stays in a register unless the address escapes before unknown calls |
| E9 `e9_rust_large_moves` | do compiler-inserted large moves depend on opt level? | same safe program: **stack-overflow abort at O0**, success at O1/O3; O0 builds `Box::new([7u8;4MiB])` on the stack then `memcpy`s, O3 allocates and `memset`s in place |
