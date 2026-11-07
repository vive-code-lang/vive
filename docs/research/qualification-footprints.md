# Qualification dependencies and reusable installations

A future **opt-in, command-specific installation profile** could separate actual
compiler/build inputs from the provider graph loaded for one qualification.
This could avoid a new33-path source review when only companion SPEC editions
change. It is not sound to replace the current exact-tree guard with the existing
sixteen equality checks alone. No guard, approval, cache, default or historical
receipt changes here. This source review was authored during the normal02 hold;
that normal replay subsequently passed at `7c1d1be3e`. The proposal remains unimplemented.

The current policy has useful advantages: a simple whole-tree identity rejects
unknown changes, retains an exact before/after ledger, exposes unrelated changes
for human review and does not depend on a newly maintained dependency extractor.
Its cost is conservative invalidation: f168→d985 changed only the paired Core
specifications, while the actual ab2 tools and loaded provider bytes stayed fixed.
Those old tools remain ab2; neither policy can relabel them as a d985 build.

Local primary sources establish distinct dependencies:

| Role | Actual dependency and boundary |
| --- | --- |
| Compiled command | `core/FrontendMain.lean`, `core/NativeMain.lean`, `core/tools/CompiledDeclarations.lean` and their transitive Lean imports. These roots live outside `core/Vive`; checking only that subtree misses inputs. Other mains need their own admitted command scope. |
| Build installation | `core/lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, build arguments/configuration, actual Lean/Lake/compiler/linker installation and package products. Current manifest has no external Lake packages; Lean/Std and Lake remain external dependencies. Installed `Lake/Version.lean` uses `Lean.githash`, which identifies the Lean installation, not the Vive source revision. |
| Embedded DSL | `KeyProcedures.lean:115` includes `structural_keys.vive`; `Core/Native/ScanKernels.lean` includes `byte_scans`, `byte_search`, `word_byte_lanes`, `ieee_bits`. Lake lists four top-level inputs; `word_byte_lanes` is the fifth actual embedded member. Lazy kernel selection parses captured strings, not today's on-disk DSL files. |
| Loaded source | `Source/Module.lean:visit/load` resolves the requested canonical root, explicit imports and selected implementation substitutions. `Compiler/Load.lean` checks those files; declaration `--snapshot` derives its entire interface from that same ordered source/text tuple. Reader's one-file graph and the variant's seven-file graph are different keys. |
| Export configuration | `Compiler/Options.lean` handles module substitutions, optimizer options, exact foreign/asm grants, workspace/value roots. `LoopProfile.lean` reads `VIVE_LOOP_PROFILE`; `NativeMain.lean` can read a host-member file. These are dependencies even with unchanged ELFs and provider bytes. |
| Native compilation | Actual generated C, transport/observer/provider sources, selected runtime headers and their transitive includes, actual Clang/SDK/system headers/linker/libraries, argv and environment. `vive_core.h` includes `allocation.h`; frame code also includes `runtime.h`. Unchanged nativeC bytes do not establish unchanged headers. |
| Reference/Source tooling | The retained runtime invokes `lake env lean --run surface/tests/results/Reference.lean`; it imports Vive and Lean and consumes installed `.olean`/native products beyond the three CLI ELFs. Surface admission additionally depends on its Python compiler/tool sources, runtime/options and full Source graph. Core equality cannot excuse a changed Surface checker. |

An initial profile should admit only explicitly named check/snapshot/export
operations. `FrontendMain.lean` delegates `package` to on-disk
`tools/packages/build.py`, which loads further Python modules, package data,
compiler/configuration and runtime sources. Optimizer probe/replay routes read
other files or `CC`; Rust-host helpers add environment-selected tools/libraries.
Those routes must refuse under an ordinary three-ELF profile until separately
closed. No implicit whole-stdlib read was found in ordinary Source.load; this
does not excuse embedded DSL or command-selected files.

The practical first inventory can conservatively include every tracked
`core/Vive` file, relevant root mains, query/tool sources, build records and five
embedded files, enumerated individually with path/mode/blob/count/bytes. Enumerate
the runtime include directory for a native profile. New matching source files,
imports, side inputs or shadow headers require review, not automatic admission.
An earlier source-only inventory at8fac counted644 files/4,430,986 bytes; that is
historical sizing, not a current inventory or measured speed result. Do not count
that directory collection as one source dependency or hash the entire roughly
2GiB Lake output directory on every request.

Keep two assertions separate: exact artifact bytes were used; a trusted build/
installation record associates those artifacts with an explicit source manifest
and producer Git revision. Manifest equality does not prove that correspondence,
reproducibility, tamper resistance or native correctness. A reviewed immutable
installation can retain genuinely old compiler identity after unrelated checkout
edits. A claim about executable inputs from a mutable checkout still needs fresh
byte checks, membership checks and final freshness. Mtime/inode shortcuts alone
cannot establish either claim. An interpreted Reference profile must explicitly
bind its installed import products or remain on the current conservative policy.

Minimal independent controls before adoption:

1. Change a main, compiler module, build option, embedded member or actual ELF,
   preserving displayed version/mtime where possible: invalidate/refuse. Add an
   unlisted dependency/import: refuse rather than silently extend the inventory.
2. Change only SPEC, a benchmark, or an unloaded library: the proposed narrow key
   may stay equal, but report the changed checkout tree truthfully. Newly importing
   that library, or changing an unselected loaded helper body, must invalidate
   even if the selected public signature remains equal.
3. Retarget an import symlink to equal bytes: final actual loader requery must
   detect changed canonical observations. Byte-only rechecks do not resolve it.
4. Change a runtime/header/SDK input or add a shadow include: invalidate the native
   profile despite identical compiler ELFs. Change exact grant/configuration,
   member file or `VIVE_LOOP_PROFILE`: bind a different input or refuse.
5. Replace Lean/Lake/package/Reference import products, or Source/Python tooling:
   their respective profiles must fail despite unchanged Core CLI artifacts.
   An out-of-profile package/probe command must not inherit a cache hit.
6. A cache hit must retain the original producing pins/full interface/closure and
   refuse stale or partial evidence; removing ordinary semantic admission or
   treating an optional optimizer summary as its substitute must fail controls.

Root can stage this as development tooling research: freeze one explicit inventory
and command profile, independently freeze the controls, qualify a small actual
check/query cohort against the current conservative policy, then decide whether
to introduce a new opt-in cache/invalidation rule. Core owners review compiler/
build boundaries; Surface integration owners retain admission, provider roles,
exact custody/ABI/grant checks and receiver freshness. Required semantic checks
stay required. Optional optimization/performance summaries and archived timing
evidence remain separate. No language syntax, semantic guarantee, compiler-speed,
deployment, native proof or whole-agent efficiency claim follows. Any future
promotion uses Conventional Commits; none is authorized in this source-only task.

The [embedded-input experiment](embedded-build-inputs/README.md) independently
reproduces one concrete dependency failure under the pinned toolchain. Its
focused fix belongs to Jeff's Core work; this broader installation proposal
requires its own inventory, causal controls and current-policy comparison.
Surface tracks this investigation under S4. Correctness and freshness checks
remain mandatory; a reusable build is never evidence that an edited program
has passed semantic admission.
