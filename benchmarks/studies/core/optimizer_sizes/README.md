# Collection and loop-version ELF footprints

These studies rebuild the Linux x86-64 artifacts measured during the original optimizer work. They run the original correctness checks before reporting sizes. Both accept a prepared Core before and after unification, two historical Core issuers for each panel, Clang++, and Rust.

```sh
./benchmarks/bench study core-collection-linked-text
./benchmarks/bench study core-loop-version-symbols
./benchmarks/bench study core-collection-linked-text -- --full --jobs 4
./benchmarks/bench study core-loop-version-symbols -- --panel frame-equality --artifacts /tmp/frame-size
```

The first command measures a linked vector executable and checks its 32-item digest and allocation-refusal result. The full collection run rebuilds separate vector, deque, map, reserved-vector and reserved-map executables for each provider. It also checks the 65,536-item histories. `linked_text_bytes` counts the single ELF executable `.text` section with GNU `size -A`. Rust links its standard library into this image. The Clang++ image may call shared libstdc++, whose file is outside this measurement. The separate `application_object_text_bytes` counts all retained `.text*` sections in Vive's partially linked application object before the driver and runtime are linked.

The loop study starts with the first raw-transform panel. `--full` adds the normalized loop-header and equality-header panels, each with its raw-buffer and copied-frame product. The original `nm -S --defined-only` observer measures named functions in each linked executable. Copied-frame C++ and Rust products contain both the common frame adapter and the language-specific transform. The disassembly observer counts static `vpaddq` instructions, and the original check library validates status, partial writes and released storage.

Use `--panel`, `--case`, and repeatable `--role` to isolate an observation. The role names `baseline` and `candidate` refer to the two historical compiler revisions in that panel. `before` and `after` select `b5df8260c` and `c6014b6e7`. The historical program, its imported library definitions and the independent C++ and Rust controls stay pinned to the panel's source revision. Each selected Core issuer uses its matching frame adapter. The unified adapter uses the checked optimizer frame export.

The six original receipts used Ubuntu Clang 18.1.3, Rust 1.95.0 and x86-64-v3. Supply the matching SDKs with `--clang`, `--clangxx`, and `--rustc`. A cold run builds each required Lean 4.19 issuer once under `--issuer-cache`. Reuse existing products with `--core` and `--before-core`. Pass `--report FILE` to keep every measured quantity and its historical counterpart, and `--artifacts DIR` to retain the linked images, application objects and selected disassembly. The measured quantities are static bytes and instruction sites. The untimed application checks use their original executable entry points.

For the copied-frame diagnosis, select `--panel frame-header --role before --role after` and add `--frame-control scalar`, `no-inline`, or `checked-loop`. The scalar build disables Clang’s loop and SLP vectorizers. The no-inline build moves helper bodies out of the exported function. The checked-loop control bypasses the compiler's disjoint fast path in the issued C while retaining all original checked operations and refusal exits. Each control recompiles the actual frame and reruns the 237 original histories.

[Copied-frame vectorization issue](https://github.com/vive-code-lang/vive/issues/255)
