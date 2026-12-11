-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Entry
import Vive.C.Scalar.Adapter.Transfer

/-! Word inputs to a scalar C wrapper already have the width of
    its parameters. Its private result slot occupies a visible
    formal position on both sides of the correspondence. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.C.Scalar.Scoped (frame)
variable {a : Adapter} {h c : Worker}

abbrev Carried (a : Adapter) (xs : List Int) :=
  ∀ i : Nat, (a.inputs[i]?).map Variable.ty = some .u64 → ∃ v : UInt64, xs[i]? = some (v.toNat : Int)

theorem parameters (calls : a.Calls c) (range : Carried a xs) : Inputs c xs := by
  intro i h
  have m : (c.params.map Variable.mode)[i]? = some (.u64,false) := by
    simpa only [List.getElem?_map] using h
  rw [calls.2] at m
  have prev : i < (a.inputs.map Variable.mode).length := by
    by_cases yes : i < (a.inputs.map Variable.mode).length
    · exact yes
    rw [List.getElem?_append_right (Nat.le_of_not_gt yes)] at m
    have possible := List.mem_of_getElem? m
    simp at possible
  rw [List.getElem?_append_left prev,List.getElem?_map] at m
  obtain ⟨v,at_,mode⟩ := Option.map_eq_some'.mp m
  have ty : v.ty = .u64 := (Prod.mk.inj mode).1
  exact range i (by simp [at_,ty])

theorem finish (calls : a.Calls c) :
    a.finish i caller (.returned flag ((frame h c).cut s)) = a.finish i caller (.returned flag s) := by
  have len := congrArg List.length calls.2
  simp only [List.length_map,List.length_append,List.length_singleton] at len
  have seen := Scoped.parameter (h := h) (c := c) a.inputs.length (by omega)
  cases flag <;> simp only [Adapter.finish,Adapter.publish,Scoped.View.cut,Scoped.clip,seen,↓reduceIte]

theorem called (p : Pair h c offer) : a.Calls h ↔ a.Calls c := by rw [Adapter.Calls,Adapter.Calls,p.named,p.extends_.1]

end ViveProofs.Renderer.Motion
