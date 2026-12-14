-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorCompare
import Vive.Core.Reference.Library.WordVector.Comparison
import Vive.Core.Reference.Library.Adapter.Forward

/-! Select the generated comparison for unsigned words. -/
namespace Vive.Core.Reference.Library.WordVector.Indexed
open Adapter

structure Input extends VectorCompare.Input where
  ready : ∀ (i : Nat) x, values[i]? = some x → ∃ w, x = .word w

def Input.answer (r : Input) : Option UInt64 :=
  match r.values[r.a.toNat]?,r.values[r.b.toNat]? with
  | some (.word x),some (.word y) => some (IR.Bin.order.eval x y)
  | _,_ => none

def Input.spec (r : Input) := r.toInput.response r.answer

private theorem compared (r : Input) (h : Body q Comparison.order.code 2) :
    r.toInput.compared p q r.answer 4 := by
  unfold VectorCompare.Input.compared Input.answer
  cases hx : r.values[r.a.toNat]? with
  | none => rfl
  | some x =>
    obtain ⟨a,rfl⟩ := r.ready _ x hx
    cases hy : r.values[r.b.toNat]? with
    | none => rfl
    | some y =>
      obtain ⟨b,rfl⟩ := r.ready _ y hy
      exact ⟨_,rfl,Comparison.order.compares h a b 1⟩

variable [DecidableEq Instr]
def read? (p : Checked) (q : CheckedProc) : Option (Implementation Input.spec p q) := do
  let w ← Worker.find? p q 3 (fun cmp => body? cmp Comparison.order.code 2)
  let h ← body? q (VectorCompare.code w.name) 2
  return ⟨⟨10,0⟩,fun r => r.toInput.executes w h.down (compared r w.cert.down)⟩

def method :=
  (Raw.rule "WordVector.Indexed.Input.spec" "A shared vector of words and two indices"
    "Returns 0 for less, 1 for equal or 2 for greater in unsigned order"
    "An invalid index leaves the answer vacant" "Preserves the vector, indices and memory"
    "constant" Input.spec read?).forward {width:=4} (fun _ => rfl)

end Vive.Core.Reference.Library.WordVector.Indexed
