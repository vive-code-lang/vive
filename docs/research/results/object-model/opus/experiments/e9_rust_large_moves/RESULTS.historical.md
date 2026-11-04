> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# E9 — Compiler-inserted large moves depend on optimization level, and so can an observable failure (observed)

Toolchain: rustc 1.98.0 / LLVM 22.1.8, x86-64 Linux. Source `src/moves.rs`; expected `EXPECTED.txt` (`boxed_sum=29360128
moved_sum=8386560`); full log `raw/run.log`; disassembly `raw/boxed_O0.asm.txt`, `raw/boxed_O3.asm.txt`; GOT slots
`raw/boxed_O3_got_slots.txt`, `raw/boxed_O0_got_slot.txt`. The work runs on a thread with an explicit 1 MiB stack, so the result does not
depend on the host ulimit.

| opt-level | outcome | `boxed()` = `Box::new([7u8; 4 MiB])` |
|---|---|---|
| 0 | **`thread '<unknown>' (…) has overflowed its stack` / `fatal runtime error: stack overflow, aborting`, exit 134** | 4 MiB stack probe loop (`subq $0x400000,%r11` … `subq $0x1000,%rsp`), fill on stack, `box_new_uninit`, then `memcpy` 4 MiB to the heap |
| 1 | matches expected | no stack temporary |
| 3 | matches expected | `__rust_alloc(0x400000, 1)` through the GOT, then tail-jump to `memset(ptr, 7, 0x400000)` (`handle_alloc_error` on null): construction in place |

`moved_twice` (`let a = make_big(); let b = a; let c = b;`, 32 KiB) keeps a single 32 KiB frame at O1/O3 (one page-probe sequence);
the two source moves add no copies there. I did not isolate O0's frame for it (the symbol grep matched a closure instance), so no
O0 claim is made for that function.

## Interpretation
- This addresses the gap I flagged as D3 in `review_for_astra.md`. Source-level moves are physical copies at O0 and disappear at O1+. For a
  large enough value, the difference is an **observable failure** (stack overflow abort) that depends on the optimization level.
- The legitimate core of the owner's "everything is std::move" complaint is this: Rust specifies no guaranteed in-place construction
  (contrast C++17 P0135), so where a large value lives depends on the optimizer.
- For Vive, construction into a result slot (`out` / `-> T`) and into a fresh owner should be a **lowering guarantee independent of profile**
  (G2/G3 in `report.md` §9.3). Otherwise "identical observable behaviour across optimization profiles" (first-principles hard constraint)
  fails on resource exhaustion, even though the arithmetic is correct.
