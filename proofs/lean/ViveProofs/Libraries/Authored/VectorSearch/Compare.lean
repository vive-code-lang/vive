-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys
import Vive.Core.Reference.Library.VectorCompare

/-! Both indices are independent. Even refusal of the second loan
    preserves every resident, the original vector and both indices. -/
namespace ViveProofs.Libraries.Authored.VectorSearch.Compare
open Vive.Core Reference Library IndexedSort

structure Input (k : StructuralKeys.Plan) extends VectorCompare.Input where
  ready : ∀ (i : Nat) x, values[i]? = some x → k.Ready x

abbrev args (r : Input k) (order : Option Value) := r.toInput.args order
def post (r : Input k) (ok : Bool) (slots : Slots) (mem : Memory) : Prop :=
  mem = r.mem ∧
  match r.values[r.a.toNat]?,r.values[r.b.toNat]? with
  | some x,some y => ∃ n, ok = true ∧ slots = args r (word n) ∧ Rank k.order x y n
  | _,_ => ok = false ∧ slots = args r none

abbrev code := VectorCompare.code
abbrev Worker := Slices.Keyed .order code 2
def inspect := Slices.Keyed.inspect .order code 2 3

theorem run (g : Worker rs p q ty) (r : Input g.key) :
    Produces p r.policy (Machine.frame q (args r none)) r.mem (post r) := by
  suffices h : ∃ (v : Option UInt64) (n : Nat), r.toInput.compared p g.helper.proc v n ∧
      post r v.isSome (args r (v.map Value.word)) r.mem by
    obtain ⟨v,n,compared,answer⟩ := h
    exact ⟨n+6,_,_,_,r.toInput.executes g.helper g.body compared,answer⟩
  cases hx : r.values[r.a.toNat]? with
  | none => exact ⟨none,0,by simp [VectorCompare.Input.compared,hx],by simp [post,hx]⟩
  | some x =>
    cases hy : r.values[r.b.toNat]? with
    | none => exact ⟨none,0,by simp [VectorCompare.Input.compared,hx,hy],by simp [post,hx,hy]⟩
    | some y =>
      obtain ⟨n,v,call_,ranked⟩ := g.relates r.policy r.mem x y (r.ready _ x hx) (r.ready _ y hy)
      refine ⟨some v,n,?_,?_⟩
      · simp only [VectorCompare.Input.compared,hx,hy]
        exact ⟨v,rfl,call_⟩
      · rw [post,hx,hy]
        exact ⟨rfl,v,rfl,rfl,ranked⟩

end ViveProofs.Libraries.Authored.VectorSearch.Compare
