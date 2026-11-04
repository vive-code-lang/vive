> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# E7 — Generic instance duplication vs sharing across crates (observed)

Toolchain: rustc 1.98.0 / LLVM 22.1.8, x86-64 Linux. Crates: `vgen` (generic definitions) ← `c1` (instantiates
`work::<u32>` and `work_rec::<u32>`) ← `e7` (binary, instantiates the same two instances directly). Commands in each
`raw/<variant>.log`; expected output `EXPECTED.txt` matched in all variants. Sizes: `raw/instance_sizes.txt`.

| variant | `work::<u32>` (`#[inline(never)]`) copies in final binary | `work_rec::<u32>` (no attribute, recursive) copies |
|---|---|---|
| O0 (share-generics default **on**) | 1 (binary references c1's exported `T` symbol) | 1 |
| Os (default on) | 1 | 1 |
| O3 (default **off**) | 1 (reused because of `inline(never)`) | **2** (local `t` copies from c1 and from the binary) |
| O3 + `-C lto=fat` | 1 | 1 (deduplicated) |

First run (`raw/*.run1_inline_never_only.log`) used only the `#[inline(never)]` generic and found 1 copy at O3. That
contradicted my expectation from `share_generics()` (`OptLevel::More | OptLevel::Aggressive => false`). The pinned
`rustc_middle/src/ty/instance.rs::upstream_monomorphization` explains it: the share-generics check is skipped when the
instance is `InlineAttr::Never` ("it's fine to just reuse the upstream monomorphization"). The added `work_rec` control
then showed the duplication.

## Interpretation
- Monomorphization's code-size cost is real but configuration-dependent. Release builds without LTO can carry one
  copy of the same instance per instantiating crate. Debug/size builds or LTO deduplicate. A deployment-size
  comparison must therefore pin opt level, LTO and attributes, as Vive's benchmark policy already requires.
- Instance identity is a linkage decision (`T` exported vs `t` local), separate from semantics. A Vive package ABI
  that wants both small deployments and separate compilation needs an explicit policy for *who owns* a shared
  instance (defining package, first instantiator, or the linker), not an emergent rule.
