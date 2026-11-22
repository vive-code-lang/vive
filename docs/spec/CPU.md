# Using and upgrading the CPU profiles

Start with a [native project](../../core/design/packages.md) for a program, test or library. Put public types and logical `fn` definitions in braced modules, or write the corresponding indented procedures. A package can also contain value functions and physical Core procedures. The [Surface](../../surface/spec/SPEC.md#typed-cpu-programs) and [Core](../../core/spec/SPEC.md#typed-cpu-programs) references describe the checked contracts shared by those forms.

## Supported targets

| Interface | Linux x86-64 | macOS arm64 | Boundary |
| --- | --- | --- | --- |
| Source checking and Core Reference | Supported | Supported | Reference executes modeled operations. Foreign code requires a model or a native caller. |
| Native CPU programs, tests and libraries | Supported | Supported | The package compiler emits C and invokes the host C toolchain. Use the host's headers, linker and libraries. |
| Fixed scalars, C objects and scoped C or Rust borrows | Supported | Supported | The selected export must admit all types and exits. The caller supplies live objects with the declared alignment, validity and separation. |
| Borrowed plugin interfaces | Supported | Supported | Use the matching table and state. Keep the library loaded for all calls. See the [plugin example](../../core/tests/integration/open_interface/README.md). |
| Files, TCP, child processes and synchronized tasks | POSIX and pthreads | POSIX and pthreads | The root package grants the declaring modules. The providers and OS implement the effects. |
| Source debugging and language server | Native debug information and LSP | Native debug information, dSYM and LSP | Optimizations can combine or remove source sites. |
| Experimental owning Rust adapter | Selected little-endian ELF profiles | Outside the supported profile | Separate from borrowed exports. See [VC-013](../../core/spec/SPEC.md#vc-013). |

The matrix describes the intended interfaces. A run qualifies only the recorded host, toolchain, revision and cases. CPU-specific assembly, ambient floating-point operations and vector instructions have their own target requirements. Portable packed word operations can use scalar lowering. A cross-compilation does not establish execution on the destination. The standalone numeric control can emit a Wasm kernel. Full CPU packages on Wasm, Windows and devices are outside this edition.

## Compatibility policy

Vive is a research language. Pin the compiler and standard library by Git revision for a reproducible release. Record the paired edition and contract revision, the native target, compiler flags, grants and dependency revisions. Keep the application manifest and `vive.lock` together. The lock records selected dependencies and revisions. Editable files still come from the working tree.

| Boundary | Compatibility rule |
| --- | --- |
| Source | An additive change preserves the meaning of previously supported programs. A change to accepted syntax, value interpretation, authority, lifetime or observable behavior that breaks existing programs requires a new edition, a contract revision and migration instructions. A correction to prose alone can retain both numbers. |
| Public procedure | Review qualified identity, type parameters, requirements, access modes, exit payloads, loan origins and effects. Compare `vive package interface DIR` or the logical `signature` query before updating callers. A changed implementation must still satisfy the published contract. |
| Native ABI | Publish the generated header with the matching library. Preserve public symbols, object layout and calling convention for an ABI-compatible update. Regenerate client declarations when any of these changes. Internal worker names and frames are compiler choices. |
| Packages and caches | Rebuild `.vpkg` archives and native clients with the selected compiler and target after an incompatible change. An archive contains trusted compiler output. Internal caches and intermediate formats carry no cross-revision compatibility promise. |
| Persistent data | Define byte order, field widths, tags, validation and migration in the application's codec. An in-memory `repr C` layout includes target padding and does not define a portable file or wire format. |

A larger accepted source profile can expose an ambiguity in an earlier program. Check the diagnostic, qualify the selected declaration or spell out its argument types. Keep public signatures explicit. Use `val`, `edit`, `take` and returned origins to communicate custody in a logical frame. Native grants belong in the final host's manifest. Adding a dependency never authorizes its native effects by itself.

## Release checks

1. Review the [changes](CHANGES.md) since the pinned edition. Preserve stable rule IDs and the previous evidence when broadening a profile.
2. Run `./vive deps DIR`, review any changed selections and update the lock deliberately. Run `./vive check DIR --locked`, `./vive build DIR --locked` and `./vive test DIR --locked`.
3. On each target being qualified, run `python3 scripts/specs.py --cpu-conformance /tmp/vive-cpu.json` from the repository root. The [conformance table](../../core/spec/SPEC.md#cpu-conformance) maps each executable client to its contracts. Both paired references derive the table from the [manifest](compatibility.json). The report records each actual status, standard output and standard error.
4. Run the applicable independent [Core and reader checks](README.md#normal-commands). Compare real service behavior and persisted output across upgrades. The [durable key-value study](../../benchmarks/studies/durable_kv/README.md) exercises journal recovery and concurrent commits separately from timing.

A successful compiler build, a fixture pass, a native run and a theorem provide different evidence. The scheduler certificate covers its modeled projection. Native C rendering, foreign implementations, linker behavior, filesystems and devices remain separate trust boundaries.
