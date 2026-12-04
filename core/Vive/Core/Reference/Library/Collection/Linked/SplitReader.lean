-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.SplitService

/-! The selected split wrapper checks the cut before subtracting.
    Its successful path transfers the smaller side to the
    fresh list and publishes the two owners in source order. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Split
open Adapter
variable {k : Checks}
private theorem fits (x : Request) : tail x<2^64 := by have h := small x.src; unfold tail length; omega
private theorem valid_ (x : Input k) : IR.Cmp.le.eval x.val.cut (length x.val).toUInt64=k.valid := by
  have v := cmp_le x.val.cut.toNat_lt (small x.val.src)
  rw [←valid x]; simpa [inside,count,length] using v
private theorem choice (x : Input k) : IR.Cmp.lt.eval x.val.cut (tail x.val).toUInt64 = !k.back := by
  have v := cmp_lt x.val.cut.toNat_lt (fits x.val)
  rw [←back x,backward]
  change _ = !(decide (tail x.val≤x.val.cut.toNat))
  simp at v
  rw [v]
  by_cases h : x.val.cut.toNat<tail x.val <;> simp [h] <;> omega
private def compare (k : Checks) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (world k) op a b) :=
  match op,a,b with
  | .le,.ref .cut,.ref .len => some ⟨k.valid,valid_⟩
  | .lt,.ref .cut,.ref .rest => some ⟨!k.back,choice⟩
  | _,_,_ => none
private def calculate (k : Checks) (op : IR.Bin) (a b : Number Mark) : Option (Calculation (world k) op a b) :=
  match op,a,b with
  | .sub,.ref .len,.ref .cut => if valid : k.valid then some ⟨.ref .rest,fun x => by
      have h := word_sub ((inside_ x).mpr valid)
      change (length x.val).toUInt64-x.val.cut=(tail x.val).toUInt64
      simpa [count,tail] using h⟩ else none
  | _,_,_ => none
def paths [DecidableEq Instr] (p : Checked) : Cases spec Checks Mark (Payload Mark Object) p where
  all := all
  covers := covers
  world := world
  classify := classify
  pattern := pattern
  meaning := meaning
  reader k := {compare:=compare k,calculate:=calculate k,primitive:=structured? (@env k),worker:=worker p k}
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (paths p).certify? q
end Split
end Linked

end Vive.Core.Reference.Library.Collection
