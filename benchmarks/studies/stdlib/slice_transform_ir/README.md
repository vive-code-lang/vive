# Slice clone, fill and range-transform instruction counts

These four Linux studies run the historical checked callers and native controls on 4,096 and 65,536 elements. Each operation has two measurements. One Callgrind process counts the exported call, including setup, digest and destruction. Another counts the operation alone. The original reader verifies that the operation's named inclusive edge in the whole call has the same count as the separately marked region.

| Normal study | Source and checked compiler | Complete original scope |
| --- | --- | --- |
| `stdlib-slice-clone-instructions` | `1f8e5a510` with `943f4c94` | 16 word/owner clone geometries, Vive and Clang++, 64 instruction counts |
| `stdlib-slice-fill-instructions` | `676edd137` with `e6af1622` | 22 word/owner fill geometries, Vive, Clang++ and Rust, 132 instruction counts |
| `stdlib-range-transform-scalar-instructions` | `1f8e5a510` with `943f4c94` | 36 two-buffer, disjoint-sibling and within-buffer geometries, Vive and Clang++, 144 instruction counts |
| `stdlib-range-transform-checked-copy-instructions` | `8217c55a6` with `72d9d919` | The same 36 geometries with the checked word-copy lowering, 144 instruction counts |

Run `./benchmarks/bench study STUDY` for one word and one owning geometry. Add `-- --full` for the complete original grid. Pass `--profiles-out DIRECTORY` to keep the real Callgrind files, and `--json-out FILE` for the commands, counts, callee edges and result digests. Cold preparation uses the original Git sources and producers, Lean 4.19.0, Clang 18, Valgrind 3.22, and Rust 1.88 for the fill control. Set `--rustc` to the Rust 1.88 executable and put the Lean 4.19 tools on `PATH`. The first preparation runs the full historical qualification and retains each executable for subsequent replays.

On Xeon 8573C, all 484 full-grid counts and all 36 normal-default counts matched the historical tables exactly. The 65,536-element direct word clone used 852,327 instructions in the marked Vive region and 524,727 in Clang++. Fresh deep clones used 16,320,891 and 16,648,407. Full word fill used 28,696, 28,705 and 28,708 in Vive, Clang++ and Rust. Reusing an owner's allocation used 1,835,339, 393,572 and 590,164 respectively. The original checked owner client selects a clone strategy at runtime and carries a cancellation count.

Copying 32,768 words toward a higher overlapping address used 524,316 marked instructions in the scalar checked loop. The selected lowering used 24,621, compared with Clang++ at 24,623. Copying in the other direction changed from 458,772 to 262,154, compared with Clang++ at 262,156. The separate overlapping-copy clock measures elapsed time inside a prepared operation. The clone-into-existing slice clocks likewise use separate callers and timing windows. [Fresh qualification](qualification-linux.json) · [Raw marked observations](observations.json.gz)
