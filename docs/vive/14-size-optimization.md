# Smaller binaries: attribution, sharing and selective specialization

The Linux x86-64 arithmetic kernel shrank from 13,256 to **1,848 bytes** (86.1%). It kept both exports, overflow checks and unwind metadata. Most of the reduction came from linker layout. A smaller arithmetic helper also reduced the code executed per call. The measurements below cover the shared library built by the [numeric compiler](../numeric-control.md).

A second experiment supports a more consequential design choice: share representation-compatible bodies, prove redundant index checks unnecessary, and specialize only selected hot layouts. Equally tuned Rust can use this policy too. The evidence supports a compiler strategy, not intrinsic superiority of a new syntax.

The later Rust 1.98.0/LLD 22 retune preserves the narrow result: candidate Os 1,848 bytes, candidate O3 1,864, tuned direct-trap Rust 1,904. Overflow fixtures and the three optimization controls were rerun. The older 1.87 record and artifacts remain intact. [Retune commands, environment and raw samples](results/arithmetic-rust-1.98.json). Reproduce with `RUSTUP_TOOLCHAIN=1.98.0 .venv/bin/python experiments/retune_arithmetic.py`.

## What actually changed

1. Native checked multiplication uses Clang's overflow intrinsic. The previous portable divide-based test remains on the bare Wasm path. Overflow still traps; signed C overflow is never used as an optimization assumption.
2. Native linking uses LLD when available, with section collection, no build ID, RELRO, a non-executable stack and no writable executable load segment. The system linker remains a logged fallback. No ELF-header overlap, deleted section table, runtime packer or executable-stack trick is used.
3. The native `size` profile parses/checks once, builds `-O3`, `-Os` and `-Oz`, then chooses the smallest linked artifact. Ties prefer O3, then Os, then Oz. This bounded release search costs three backend invocations; development and speed builds use one. It selects Os for this kernel. A size tie does not prove equal speed on another program.
4. `--export NAME` explicitly selects ABI roots and allows hidden unreachable bodies to be collected. The default still exports every source function for compatibility. `--unwind-tables omit` is a separate opt-in metadata policy, with stack-walking/profiling consequences. Neither narrower exports nor omitted unwind data is counted in the equal-feature headline.

Clang documents checked builtins as defined across their input values. LLD supplies ordinary ELF linking; rustc exposes the matching optimization, overflow, LTO and unwind controls. [Clang builtins](https://clang.llvm.org/docs/LanguageExtensions.html#checked-arithmetic-builtins), [LLD](https://lld.llvm.org/), [rustc options](https://doc.rust-lang.org/rustc/codegen-options/index.html).

## Separate useful code from file overhead

| Controlled step | File bytes | Executable section bytes | Unoccupied file bytes |
| --- | ---: | ---: | ---: |
| Previous helper + system linker | 13,256 | 154 | 11,038 |
| Overflow intrinsic + system linker | 13,040 | 50 | 11,325 |
| Overflow intrinsic + LLD, Oz | 1,848 | 50 | 7 |
| Same, Os; chosen size profile | 1,848 | 49 | 8 |

Unoccupied bytes are the complement of ELF/program/section headers and file-backed sections, using the union of their file ranges. Other occupied bytes include dynamic symbols, strings, unwind data and ELF metadata. Executable section bytes include `.text` and `.plt` when present. This accounting comes from a binary parser, not a source-line estimate.

LLD packs this tiny shared file much more tightly than the system linker. Removing file padding does not imply an equivalent reduction in resident memory, page mappings or cold-start time. Those measurements remain unrun. The legacy replay fixes the old helper/linker configuration; the original measurement is preserved in [round-one results](results/size-round1.json).

## Stronger Rust controls and speed costs

| Implementation | Optimization | Unwind | File bytes | Warm median ns/call |
| --- | --- | --- | ---: | ---: |
| legacy-c | z | keep | 13,256 | 31,116 |
| candidate-current | z | keep | 1,848 | 6,308 |
| candidate-Os | s | keep | 1,848 | 4,846 |
| candidate-O3 | 3 | keep | 1,864 | 4,713 |
| rust-standard-Oz | z | keep | 2,344 | 13,063 |
| rust-standard-Os | s | keep | 2,048 | 6,210 |
| rust-standard-O3 | 3 | keep | 2,064 | 4,959 |
| rust-direct-Oz | z | keep | 1,904 | 6,893 |
| rust-direct-Os | s | keep | 1,904 | 6,223 |
| rust-direct-O3 | 3 | keep | 1,904 | 4,886 |
| candidate-omit-unwind | z | omit | 1,544 | 6,392 |
| rust-direct-O3-omit-unwind | 3 | omit | 1,576 | 4,958 |

`candidate-current` records the fixed-Oz intermediate, before the three-level selector. `candidate-Os` is the artifact selected by the current default size profile. Both Rust variants use no_std, checked arithmetic, LTO, one codegen unit, the same Clang linker driver and LLD flags. The direct-trap control additionally avoids unwrap diagnostic machinery and forces square inlining. Both exports and native overflow traps are checked independently. The omit rows are a separate comparison with metadata omitted on both sides.

The size-selected candidate is 2.9% smaller than the best-size direct-trap Rust controls, a modest 56 bytes. Its speed-profile alternative spends 16 extra bytes. The large improvement is relative to our old implementation; the modern Rust comparison is close.

Arithmetic timing uses input 10,000, 256 calls per sample, four warmup calls, eleven shuffled repetitions and one pinned CPU. The common ctypes caller is included in timings and excluded from artifact bytes. This measures a warm kernel, not application throughput. Min/max and every sample are published. CPU contention and overlapping sample ranges preclude a broad speed-superiority claim. Clang 18.1.8 and rustc 1.87.0 also use different backend versions; a version-matched toolchain study is unrun.

## Avoid duplication across many types

This is a separate backend experiment, not implemented source-language generics. All variants export `fold(data, len, kind, out) -> status`. They read one little-endian i64 field from fixed-stride records, sum in order with checked signed addition, and retain the same invalid-kind, malformed-length, overflow and null-pointer outcomes. Error paths leave the output unchanged.

The family has stride `16 + 8*kind` and field offset `8*kind`; the kind is validated. One shared loop computes the descriptor. Full specialization creates a body for every layout. Hybrid variants specialize kinds 0 and 7 (or the last kind for smaller families), keeping the shared fallback and every supported layout. All use O3, one exported ABI and unwind tables. The Rust proven controls use wrapping index additions only where the range lemmas below show that wrapping cannot occur; total accumulation remains checked.

| Implementation | 1 layout, bytes | 8 layouts | 32 layouts | 64 layouts |
| --- | ---: | ---: | ---: | ---: |
| candidate-shared | 1,832 | 1,896 | 1,896 | 1,896 |
| candidate-hybrid | 1,848 | 2,064 | 2,064 | 2,064 |
| rust-shared | 1,984 | 2,064 | 2,064 | 2,064 |
| rust-shared-proven | 1,872 | 1,920 | 1,920 | 1,920 |
| rust-monomorphized | 1,984 | 2,936 | 6,024 | 10,296 |
| rust-monomorphized-proven | 1,872 | 2,688 | 5,376 | 9,104 |
| rust-hybrid-proven | 1,872 | 2,120 | 2,120 | 2,120 |

At 64 layouts, the shared candidate is 79.2% smaller than the tuned fully specialized Rust control. Crucially, shared proven Rust is also only 1,920 bytes. Most of this gain comes from sharing policy, and is available to an appropriately structured Rust implementation. LLVM function merging can recover some duplication, but does not itself define a representation-sharing ABI. [LLVM function merging](https://llvm.org/docs/MergeFunctions.html).

The flat shared sizes depend on this affine descriptor family. Arbitrary record layouts can require a growing dictionary, type operations, drop/effect information and more branches. Those retained data bytes must count. This result does not prove constant footprint for arbitrary generics, serializers or database schemas.

### Sharing has a speed tradeoff

| 64-layout implementation | File bytes | Median ns/call | Minimum | Maximum |
| --- | ---: | ---: | ---: | ---: |
| candidate-shared | 1,896 | 8,343 | 6,743 | 19,578 |
| candidate-hybrid | 2,064 | 7,694 | 5,020 | 23,653 |
| rust-shared | 2,064 | 14,390 | 12,353 | 37,805 |
| rust-shared-proven | 1,920 | 7,910 | 6,564 | 30,830 |
| rust-monomorphized | 10,296 | 14,290 | 10,488 | 31,287 |
| rust-monomorphized-proven | 9,104 | 7,454 | 5,145 | 32,610 |
| rust-hybrid-proven | 2,120 | 7,616 | 5,002 | 25,286 |

Each call folds 16,384 records. Each sample batches 64 calls, across kinds 0, 7 and 63, with nine shuffled repetitions on one pinned CPU; the table aggregates those equally weighted kinds. Min/max includes both layout differences and host noise. These are synthetic weights, not a Defra workload distribution. Per-kind medians expose why a hot specialization can help:

| 64-layout implementation | Kind 0, ns/call | Kind 7 | Kind 63 (fallback in hybrid) |
| --- | ---: | ---: | ---: |
| candidate-shared | 7,373 | 7,909 | 14,162 |
| candidate-hybrid | 5,598 | 7,297 | 16,014 |
| rust-shared-proven | 7,134 | 7,788 | 14,294 |
| rust-monomorphized-proven | 5,630 | 7,311 | 14,304 |
| rust-hybrid-proven | 5,623 | 7,502 | 14,437 |

The hybrid is a measured middle ground, not a universal winner: it costs bytes, and some cases remain slower than full specialization. Only representative workload profiles and a declared throughput budget can choose the production policy.

## Prove redundant checks unnecessary

Z3 4.13.3 discharged **192 index lemmas** across 64 layouts in 0.189 seconds. The solver runs during this research experiment; no solver runtime is linked into the kernel. All SMT-LIB queries are in the raw result.

For each descriptor, require `stride >= 8` and `0 <= offset <= stride-8`. Let `len = rows*stride <= UINT64_MAX`; the loop invariant is `at = row*stride`, with `0 <= row < rows`. The three unsatisfiable violation queries establish that `(row+1)*stride` fits uint64, is at most len, and `at+offset+8 <= len`. Each assumption set is separately satisfiable to guard against vacuous proofs. Mathematical integers have explicit machine-width bounds. [Z3 arithmetic model](https://microsoft.github.io/z3guide/docs/theories/Arithmetic/).

The loop starts at zero and adds one stride; validating the shape preserves this invariant. Removing alignment from the model yields a real overflow counterexample. Arbitrary signed data can still overflow the running sum, so checked addition and the overflow status remain in every implementation. This also preserves prefix-overflow behavior when a later value would cancel the excess.

This is not an end-to-end compiler or memory-safety proof. Both C and Rust use audited raw FFI loads: the caller must supply an actual len-byte allocation and an aligned writable output pointer. Pointer provenance, allocation validity, aliasing, concurrent mutation and target memory semantics are trusted here. A production safe span adapter and verified lowering must establish those facts. No comparison against stronger checked-slice semantics is claimed.

## Decision for the language

Adopt ADR-008 as a provisional backend policy, traced to PRO-040, CON-037 and REQ-014/021/023:

- Type-check generics once, then share only compatible representations and operation/effect contracts. Include dictionaries and runtime support in retained bytes.
- Keep checks unless a validated range/layout fact proves the failure unreachable. Unknown, timed-out or invalidated proof results retain the check. Preserve checked arithmetic and observable errors in every build profile.
- Use a shared fallback plus optional hot specializations. Admit a specialization only under an explicit byte budget and measured workload gain. Record roots, concrete instantiations, retained symbols and why each duplicate exists.
- Search a small set of backend optimization choices for release-size builds; expose build cost and keep edit-time checking independent. Choose using actual linked bytes, then evaluate the size/speed frontier.
- Keep host runtimes and language toolchain distribution separate from application bytes. Profile dependencies before rewriting application code.

The production compiler does not yet implement generic checking, a proof cache, automatic specialization selection or a byte-budget optimizer. The arithmetic frontend implements the intrinsic/linker/profile/export controls. The sharing/proof tools execute the proposed lowering choices on a controlled representation family.

## The larger DefraDB opportunity

The pinned Rust Lens manifest requests Wasmtime ^49.0.2 with default features disabled, explicitly retaining async, runtime, Cranelift and std. The later application build resolves 49.0.4 from Cargo.lock. Its engine is already lazily initialized and shared. Moving initialization again can affect process startup, but cannot by itself discard retained compiler code. This paragraph is a source observation; actual retained-symbol attribution is in the [application follow-up](15-defra-baselines.md). [Pinned Lens manifest](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/crates/lens/Cargo.toml), [shared engine](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/crates/lens/src/wasm/shared_engine.rs).

The next high-value test is retained-symbol attribution for the full CLI and FFI bundles, then a runtime-versus-compiler decomposition of Lens. A smaller interpreter is a candidate only if it preserves the accepted Wasm features, arbitrary newly supplied modules, host calls, fuel, epoch/cancellation behavior, memory bounds, concurrency limits and observable errors. Wasmi is a research candidate, with its own feature matrix and metering semantics; interchangeability is unproven. [Wasmi](https://github.com/wasmi-labs/wasmi).

An AOT-only deployment can move compilation out of the runtime, but it changes offline handling of new Wasm inputs unless a compatible compilation path is supplied. Count that compiler service/sidecar and cached native artifacts in complete deployment accounting. Precompiled native artifacts require a trusted provenance/version/target policy; deserialization is an unsafe boundary. Wasmtime documents minimal and precompiled embeddings; their examples are not a measurement of this Defra pin. [Minimal embedding](https://docs.wasmtime.dev/examples-minimal.html), [precompilation](https://docs.wasmtime.dev/examples-pre-compiling-wasm.html).

At this arithmetic experiment round, full Go/Rust/candidate builds, Lens-engine substitution, independent database parity suites and complete installed footprint were unrun. The later [pinned application baseline investigation](15-defra-baselines.md) records toolchain setup and actual build/check progress. No feature-equivalent Defra size victory is claimed. The [parity gate](10-defradb-parity.md) remains mandatory; removing Lens or networking does not satisfy it.

## Reproduce and inspect

Use a disposable copy of the repository for the full sequence below. The scripts write reports under `docs/vive/results/` and rebuild this page. The [experiment guide](../../experiments/README.md) shows how to run a single probe in scratch space.

```bash
.venv/bin/pip install -r requirements/research.txt
./vive experiment size-optimization
./vive experiment generic-sharing
.venv/bin/python scripts/verify_size.py
.venv/bin/python scripts/build_size_report.py
./vive numeric build examples/prototype/kernel.vive --target native --profile size
# Explicitly narrower ABI and metadata policy; a separate deployment contract:
./vive numeric build examples/prototype/kernel.vive --export kernel --unwind-tables omit
```

`./vive experiment all-research` includes both follow-ups; `all` retains the original arithmetic/resource/scheduler suite. Native measurements require Linux x86-64, Clang, Rust and an ELF linker; generic proofs additionally require the pinned research dependency. Other targets are not inferred from the host result.

The extra regression suite passed 147 independent valid signed-multiplication pairs on each target/profile, four overflow traps per target/profile, explicit export filtering, minimum-byte selection and explicit unwind omission. This supplements the original arithmetic safety and resource regressions. Each layout implementation passes five fixture lengths per kind plus nine error/edge cases (329 at 64 layouts).

Evidence: [arithmetic attribution, commands, timing samples and hashes](results/size-optimization.json), [sharing, exact solver queries and raw timings](results/generic-sharing.json), [regression results](results/size-verification.json), [source retrieval provenance](data/size-sources.json). Generated C/Rust, layout schemas and ELF artifacts are reproducible under `experiments/out/`; the raw reports retain source and artifact hashes.

Measured on Intel(R) Core(TM) Ultra 9 185H, Linux-6.18.54.1-microsoft-standard-WSL2-x86_64-with-glibc2.40. Arithmetic record: 2026-10-24T18:10:08.190973+00:00; sharing record: 2026-10-24T18:13:20.408546+00:00. Compiler versions, selected CPU and every build command are retained in the JSON. Repetition on clean hosts and real workloads is required before setting a production budget.
