# Bounds from ordered cursors

In a filter or compaction loop, the read cursor advances on every iteration and the write cursor may advance only on a match. If a read succeeds at `read` and `kept ≤ read`, a store at `kept` in the same owner is in bounds. The ordinary compiler proves this relation on the original checked program. A failed read still takes its original edge with all prior writes intact.

In the first-draft compaction program, `kept ≤ read ≤ n` holds at the loop header. The `read != n` edge gives `read < n`, so `read + 1` cannot wrap. The successful read proves the newly read position exists. A kept word can then advance the write cursor to at most that position. The compiler removes the bounds branch at that store. The two-word input `[2, 7]` still fails at the scan read. The independent odd-value filter reads into a separate work buffer and increments its read cursor before testing the value. Its store uses a bound established before that increment. [Compaction](../holdout/compact.vive) · [Odd-value filter](select-odd.vive)

The compiler selects an unchecked dynamic access, a different index used on the same owner, and a related comparison operand when the budget permits. It tracks strict and weak order between the selected words, small literals and the owner length. Each edge stores at most 32 relations. Intersecting all predecessors retains weak order when one path is strict and another allows equality. Calls, forks and unmodeled effects discard the cursor facts. The existing bounds analysis still supplies any checks it can prove independently. [Selection and whole-pass proof](../../../Vive/Optimize/CursorBounds.lean)

Each distinct instruction effect has a prepared set of transfer rules. The solver reuses those rules when loops are revisited and when it validates the final table. Lean checks that applying each rule preserves the meaning of its facts on a real machine step. The emitter uses a cursor fact only when the checked operand evaluates to a word and the proof supplies a real owner with that word index in bounds. [Transfer rules](../../../Vive/Optimize/CursorTransfer.lean) · [Native access proof](../../../Vive/Optimize/Access.lean)

The regression runner compares the exported C functions with independent algorithms and raw Core executions. It exercises truncated payloads, padding, wraparound, disagreeing predecessors, a load overwriting its own index, owner replacement, and indices changed by a call or a forked child. It also checks that an otherwise unreachable channel operation on the store's failure edge no longer prevents export. A channel on the compaction read's reachable failure edge still prevents export. [Regression runner](check.py) · [Failure cases](unsafe.vive)

From `core/`, run the following commands with its Lean toolchain and a CPU available on the host.

```sh
python3 bench/optimizer/cursor-bounds/check.py
python3 bench/optimizer/cursor-bounds/compile.py \
  --compiler "$BASE/nativeC" --compiler "$CAND/nativeC" --cpu "$CPU" --out /tmp/vive-cursor-compile
```
