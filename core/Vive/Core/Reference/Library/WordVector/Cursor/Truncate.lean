-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Primitive
import Vive.Core.Reference.Library.Compaction.Truncate

/-! For a vector of words, releasing the suffix leaves memory unchanged. -/
namespace Vive.Core.Reference.Library.WordVector.Cursor.Truncate
open Machine

abbrev Certificate := Library.Compaction.Truncate.Certificate
def certify? [DecidableEq Instr] (proc : CheckedProc) := Library.Compaction.Truncate.read? proc
def args (v : Buffer) (i : UInt64) := #[some v.owner,word i]

private theorem unchanged (m : Memory) (xs : List UInt64) :
    Library.Compaction.Truncate.discard m (xs.map Value.word) = m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Library.Compaction.Truncate.discard (release (.word x) m) (xs.map Value.word) = m
    rw [release,ih]

theorem Certificate.truncate (c : Certificate q) (v : Buffer) (i : UInt64) :
    Returns p policy (3*(v.len-i.toNat)+4) (frame q (args v i)) m true (args (v.front i.toNat) i) m := by
  have run := Library.Compaction.Truncate.Certificate.truncate (p:=p) (policy:=policy) (m:=m) c v.cap v.data i
  rw [Buffer.data_size] at run
  simpa [args,Library.Compaction.Truncate.args,Library.Compaction.Truncate.kept,Buffer.owner,Buffer.data,Buffer.front,
    ←List.map_take,←List.map_drop,unchanged] using run

end Vive.Core.Reference.Library.WordVector.Cursor.Truncate
