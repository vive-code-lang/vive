# Fixed byte offsets after a length test

`read_or_high` checks that a refused 24-bit read preserves a previous 64-bit value. `mix_words` combines big- and little-endian loads with modular arithmetic, a shift count greater than 63, and a full-width input. Both run against the reference machine and the normal native export path.

For speed-optimized x86-64 GCC, the compiler can store a group of private word locals in 32 bits. A comparison or byte address keeps its native width. An operation that needs the high bits keeps its input wide unless the compiler proves those bits are zero at that instruction. Calls and unsupported operations keep the existing lowering. The proof covers the selected primitives on both outcomes, their memory effects, frame entry and returned arguments. [Analysis](../../../Vive/Core/WordDemand.lean) · [Proof](../../../Vive/Core/WordDemandBounds.lean)

A parser often checks that an entire header fits and then reads several fields at fixed offsets. The general difference solver queries the guaranteed space between the index and the view extent on every incoming edge. For example, after `le 9 n` succeeds for `n = bytes.len src`, reading a little-endian word at offset one cannot take the short-input exit. The same reasoning applies to a checked field store. A value too large for its field still refuses before writing that field.

The analysis follows copies of the measured word, handles both outcomes of unsigned comparisons, and takes the smaller minimum at a join. A path that bypasses the test keeps the check. An operation that changes a relevant slot discards its fact, including a call returning through its refusal edge. The reference proof covers executions that enter a procedure from a caller. It establishes the actual length at the access and the byte effects of successful stores and oversized refusals. [Analysis](../../../Vive/Core/Difference/Plan.lean) · [Proof](../../../Vive/Core/Difference/Reference.lean)

If `n` is the length of a view, the guard `le 3 n` proves that `n - 3` is a valid offset for a three-byte field. A copy can carry this fact through a loop. Branches keep the smaller guaranteed margin, and a call that replaces the offset invalidates it on either return. The suffix fixtures exercise a checked 24-bit store, a bypass that can wrap and a join where only one arm has room for four bytes. [Source](suffix.vive) · [Reachability proof](../../../Vive/Core/Difference/Reference.lean)

From the checkout root, run `./dev check bounds --match fixed_byte_reads.py`. The suite builds the [shared Reference reader](../../../tests/integration/ReferenceCases.lean), which prepares each entry once and runs every input with fresh memory. The driver compares return values and complete memory images with independent expectations, then runs the native export at three alignments. The [fixtures](fields.vive) cover two paths that establish the same bound, a bypass, an overwritten length, a strict threshold, a rejected window and a callee that writes a byte before refusing.

Run `./dev check bounds --match BoundsTests.lean` to replay both [bounds readers](../../../tests/integration/checked_optimizer/BoundsTests.lean). The [decision reader](../../../tests/integration/checked_optimizer/Decisions.lean) inspects the checks removed from the [access fixtures](../../../tests/integration/checked_optimizer/accesses.vive). The [elision reader](../../../tests/integration/checked_optimizer/Elision.lean) checks which bounds must survive edits, calls and aliases. Select either with `--match Decisions.lean` or `--match Elision.lean`. The `optimizer` suite runs the former and `formal` runs the latter. Lake builds one `optimizerBounds` executable, and a combined run executes each selected reader once.

The byte-frame driver also exercises the independent value check on stores. After `le value 255` succeeds, or after `and byte value 255`, a store of the bounded word to an octet needs only the address check. A path that bypasses the bound or assigns an unrestricted value to the slot still checks the value before writing. The proof covers both the byte writes on success and the unchanged memory on a short-view refusal. [Source fixtures](words.vive) · [Analysis](../../../Vive/Core/StoredWordPlan.lean) · [Proof](../../../Vive/Core/StoredWordBounds.lean)

## Word copies before calls

Core uses the bounds solver for operations such as checked stores and fixed table reads. A word copied into a call preserves its full value. The compiler at `d67d0368` removes a solver trigger that existed to emit a 32-bit cast for GCC. On the original comparison, all 75 affected roots produced identical Clang objects on x86-64 and AArch64 at both O3 and Oz.

The same two DefraDB inputs went through the public `1cc730a0` compiler and the revised `d67d0368` compiler. Both ran `nativeC export` with the same source, entry and output symbol. Callgrind counted instructions in that compiler process. Clang 18 then compiled each emitted C unit at O3.

| DefraDB entry | Prior compiler instructions | Revised compiler instructions | Change | Clang object |
| --- | ---: | ---: | ---: | --- |
| `valid_utf8` | 9,360,726 | 9,353,244 | −0.08% | 1,584 bytes, identical |
| `store_wide_genesis` | 447,281,083 | 439,658,142 | −1.70% | 56,240 bytes, identical |

The second input was the frozen wide genesis producer from the checked blockstore experiment. Its emitted C went from 233,118 to 231,927 bytes. The original `957c902d` and `c0b76a25` cohort had measured the opposite change on this producer, from 439,834,922 to 447,322,512 compiler instructions. The figures describe C emission on these two inputs. Downstream Clang compile time and database run time were outside the measurement.
