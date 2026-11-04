> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# E2 — C++ `const int&` across same-unit, opaque, indirect, foreign, dynamic and LTO boundaries (observed)

Tools: clang 18.1.8 and GCC 14.2.1 (x86-64 Linux), GNU objdump 2.43; clang LTO path uses clang-18 bitcode
linked/optimized by LLVM 22.1.8 `llvm-link`/`opt -passes='internalize,lto<O2|O3>' -internalize-public-api-list=main`/`llc`
from the Rust 1.98 llvm-tools (an explicit stand-in for a linker plugin; recorded in `raw/commands.txt`).
GCC LTO uses `g++ -flto`. Sources in `src/`; every executable printed exactly `EXPECTED.txt`
(`raw/run_outputs.txt`: 12/12 lines `...=42` for clang/GCC × O2/O3 × static/dyn/LTO). No timing.

| boundary (callee `int f(const int&, const int&)` returns a+b) | clang O2 | clang O3 | GCC O2/O3 |
|---|---|---|---|
| same unit, `inline` | inlined, `lea (%rdi,%rsi),%eax` | same | same |
| same unit, `static` + `noinline` (internal linkage) | **pointer ABI kept**: caller spills both ints, passes two `lea` stack addresses, plus stack-protector canary | **ArgumentPromotion: by value**, caller is one `jmp`; callee `lea (%rdi,%rsi),%eax` | default: identical-code folding merged it into the *external* `e_cref`, so the pointer ABI was kept; with `-fno-ipa-icf`, IPA-SRA emits `s_cref [clone .isra.0]` by value and caller is one `jmp` (`raw/g++-O2-noicf.same.asm.txt`) |
| same unit, external linkage + `noinline` | pointer ABI (signature is public) | pointer ABI | pointer ABI |
| separate unit (opaque definition) | spills + pointers | same | same |
| indirect call through `volatile` function pointer | spills + pointers | same | same |
| `extern "C" int add_c(const int*, const int*)` | spills + pointers | same | same |
| shared library, in-library caller of exported `add_cref` (`-fPIC -shared`) | inlined (clang does not assume interposition) | inlined | **PLT call with spilled pointers** (GCC default semantic interposition); inlined with `-fno-semantic-interposition` |
| LTO, executable, only `main` public | noinline `e_cref`/`s_cref` become by value; address-taken `add_cref` (stored in `indirect_fp`) **keeps pointer ABI** and is called via `call *%rax` with stack addresses | same | `s_cref.isra.0` by value; `add_cref` keeps pointer ABI (address taken) |

## Interpretation (inference from these probes)
1. "Read-only borrow becomes a by-value register argument" is a standard *private* transformation (LLVM ArgumentPromotion,
   GCC IPA-SRA). Its precondition is that every caller is known and rewritable: internal linkage or LTO
   internalization, and no escaping function address. Exported, opaque, indirect, foreign and interposable entry
   points keep the declared convention.
2. Even when legal, whether it happens is policy: clang 18 runs ArgumentPromotion only at O3 (pinned
   `PassBuilderPipelines.cpp`: `if (Level == OptimizationLevel::O3)` in the inliner pipeline; unconditional in the LTO
   pipeline). GCC's identical-code folding pre-empted IPA-SRA here, so **body sharing and convention specialization
   compete**. A language that *promises* a physical convention cannot leave it to these heuristics.
3. Escaping a function *value* pins its convention, even under LTO. Function values, callbacks and
   method tables need a canonical convention, or an adapter (Swift calls these reabstraction thunks), whenever
   private convention inference is used.
4. Dynamic-linking semantics are a declared policy (GCC vs clang defaults differ). A package ABI must state whether
   public symbols may be interposed. If so, cross-symbol inlining inside the package is illegal for them.

Limits: one ISA here (see E4 for targets); `-fstack-protector` canaries are this distribution's compiler default and
inflate the by-reference sequences; tiny kernels, no timing.
