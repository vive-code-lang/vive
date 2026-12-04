-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.AppendService

/-! Validate the selected append wrapper using exact lengths,
    both reservation outcomes and a transfer bound equal to
    the shorter input length. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Append
open Adapter
variable {k : Checks}
private def empty (k : Checks) (b : Bool) := if b then k.emptyA else k.emptyB
private theorem check (x : Input k) (i : Bool) :
    IR.Cmp.eq.eval (part x i).length.toUInt64 0=empty k i := by
  have eq : IR.Cmp.eq.eval (part x i).length.toUInt64 0=decide ((part x i).length=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [IR.Cmp.eval,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (small _),UInt64.toNat_zero,decide_eq_true_eq]
  rw [eq]; cases i
  · exact congrArg Checks.emptyB x.property
  · exact congrArg Checks.emptyA x.property
private theorem larger (x : Input k) :
    IR.Cmp.le.eval x.val.dst.length.toUInt64 (total (current x)).toUInt64 := by
  rw [sum,cmp_le (small _) (fits _)]; exact decide_eq_true (Nat.le_add_left ..)
private theorem which (x : Input k) :
    IR.Cmp.le.eval x.val.dst.length.toUInt64 x.val.src.length.toUInt64 = !k.rev := by
  rw [cmp_le (small _) (small _),←reverseSide x]
  unfold reverse; by_cases lt : x.val.src.length<x.val.dst.length <;> simp_all <;> omega

private def compare (k : Checks) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (world k) op a b) :=
  match op,a,b with
  | .eq,.ref (.len i),.lit v => if h : v=0 then some ⟨empty k i,fun x => by subst v; exact check x i⟩ else none
  | .le,.ref (.len false),.ref .total => some ⟨true,larger⟩
  | .le,.ref (.len false),.ref (.len true) => some ⟨!k.rev,which⟩
  | _,_,_ => none
private def calculate (k : Checks) (op : IR.Bin) (a b : Number Mark) : Option (Calculation (world k) op a b) :=
  match op,a,b with
  | .add,.ref (.len false),.ref (.len true) => some ⟨.ref .total,fun x => by
      change x.val.dst.length.toUInt64+x.val.src.length.toUInt64=(total (current x)).toUInt64
      rw [sum,total,Nat.add_comm]; simp⟩
  | _,_,_ => none
def paths [DecidableEq Instr] (p : Checked) : Cases spec Checks Mark (Payload Mark Data) p where
  all := every
  covers := covers
  world := world
  classify := classify
  pattern := pattern
  meaning := meaning
  reader k := {compare:=compare k,calculate:=calculate k,primitive:=structured? (@env k),worker:=worker p k}
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (paths p).certify? q
end Append
end Linked

end Vive.Core.Reference.Library.Collection
