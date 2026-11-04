# Object model and call transport: independent evidence candidate

**Historical evidence retained alongside separately recorded fresh Root qualification.** These small independently authored Rust/C/C++ controls test semantic distinctions and particular compiler configurations. They do not implement a new Vive object model or establish performance, deployment size, native correctness, agent-cost superiority, or joint agreement.

| Control | Sources | Historical coverage and interpretation |
|---|---|---|
| Copy, Clone, move, Drop and forget; identity; local address-taking; callback mutation | `semantics.rs`, `observer.c` | Rust O0/O3; separate C observer. Copy assignment does not invoke the custom Clone body; address comparison distinguishes an original borrow from a copied local; `Cell` changes across a synchronous callback. |
| Cross-crate small leaf | `dep.rs`, `client.rs` | O0/no LTO and O3/no, Thin, fat LTO. The unannotated tiny borrowed leaf already specializes in the historical O3/no-LTO build. Explicit noinline C-convention and opaque function-pointer calls are distinct controls. |
| Cross-crate nontrivial body | `dep_loop.rs`, `client_loop.rs` | O3/no, Thin, fat LTO. The plain three-round loop retains a call without inline metadata/LTO in this configuration; the alternatives demonstrate available optimization, not a timing victory. |
| Separately compiled shared library | `boundary.c`, `boundary_client.c` | Live retained caller storage, identity and indirect calls across an opaque library boundary. The retained pointer is cleared before its storage dies; no dangling-pointer execution. |
| C++ move cast | `move.cpp` | `std::move` alone invokes no move constructor; actual move construction and later destruction are separately counted. |
| Movable handle to pinned storage | `round1_pinned_handles.rs` | Rust O0/O3; safe Rust only; a value moves before pinning and its pinned owning handle later moves without moving the pointee. |
| Intended compiler rejections | `invalid_move.rs`, `invalid_return.rs`, `invalid_pin.rs` | Owner reuse, returned local reference and extracting a `!Unpin` pointee through `Pin::into_inner`: E0382/E0515/E0277 in the historical toolchain. |

There are **13 successful historical runtime invocations** and **three intended compile rejections** in this packet. The separate initial C++ driver-availability failure is retained. Complete selected compile/run/IR command receipts are in `historical/commands/`; generated IR is in `historical/ir/`. Full symbol-tool receipts are compressed once in `historical/symbols/`.

`historical/assembly/` contains complete disassembly blocks for the authored functions, extracted after the experiments. Each extraction has the original command, status, selected symbol names and hash of the original full stdout. Unrelated Rust runtime/library bodies are omitted; this is **not** a full binary listing or whole-program size record. Compiler-merged aliases may have only one disassembled body; full symbol receipts retain that evidence. Source and extraction transformations are listed in `CURATION.json`; `MANIFEST.json` inventories the final candidate.

Historical experiment paths are normalized to literal `$EXPERIMENT_ROOT`. This is an evidence placeholder, not an instruction to run the JSON as shell commands. Original source files are byte-identical; normalization and extraction are not new measurements. See [provenance](PROVENANCE.md), [expectations](EXPECTATIONS.md), and [failures/adaptations](FAILURES_AND_ADAPTATIONS.md).

## Replay runner and separate qualification

`replay.py` is a newly authored proposal, not the historical harness. It requires Python 3.10+, installed `rustc`, Clang with C++ support, `objdump`, and `nm`; full replay currently targets Linux/ELF. Paths are relocatable; other OS profiles are unqualified. No Cargo, downloads or toolchain installation is performed.

```sh
python3 -B replay.py --output-parent /tmp
```

Root subsequently ran this exact runner: 67 commands passed, including 13 runtime
invocations and three intended compiler rejections. Separate failure controls
verified missing-tool/startup failure and interrupted-output capture. These are
functional/runner checks, not performance or native correctness evidence.
Original historical receipts keep their original pins; no result is relabeled.

The runner creates a fresh unique directory outside this packet and archives all 13 source files, the expectation file and the runner text in `inputs/`. `INPUTS.json` records their exact bytes and SHA-256 hashes; compilation and expectation loading use those snapshots. Every command receipt links to the hashed input manifest. The runner text is archived for provenance, not re-executed.

It records commands/stdout/stderr/exit codes, imposes per-command timeouts, and fails nonzero for missing tools, compile/runtime failures, mismatched literal output or a wrong rejection diagnostic. Child commands use `LC_ALL=C` and `RUSTUP_AUTO_INSTALL=0`; installed tools are required. It checks the historical compiler pins by default; `--allow-toolchain-drift` explicitly requests a new-toolchain comparison. Generated assembly is exploratory, not matched against fixed opcodes. Functional agreement does not guarantee an optimizer selected the historical shape.

Once a fresh writable run directory exists, startup and command failures are recorded in `STATUS.json`. A caught interruption terminates the child's process group and saves its accumulated stdout/stderr before reporting failure. Invalid arguments or failure to create the run directory can only report to stderr. Forced termination, repeated interruption during cleanup, disk/write failure and descendants escaping their process group can defeat complete receipt capture; this is a trusted local experiment runner, not an execution sandbox.

Successful runs clean their own binaries after checking active consumers; input snapshots, receipts and IR remain. The `/proc` check is a best-effort observation, not a race-free coordination mechanism; use `--keep-builds` when a reviewer will need binaries. Failed runs retain their isolated artifacts and receipts for review; clean that exact run's build directory after its last consumer. The historical binaries were already cleaned; this candidate contains no executable build outputs or cache.

The [current Core asm note](CURRENT_CORE_ASM_NOTE.md) separately audits published `e8e686e1` source boundaries. It is not an execution of that Core revision. Publication requires separate review; a prospective qualification handoff uses `test(research): qualify isolated object model replay`.
