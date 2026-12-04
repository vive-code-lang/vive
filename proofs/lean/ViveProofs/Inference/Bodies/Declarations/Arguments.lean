-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Operators

/-! Typing the ordered arguments yields exactly the positional
    product of their individual judgments. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

def Accepts (p : String) (w : World) (e : Expr) (t : Ty) := ∃ ds, Bodies.Typed p w e t ds

theorem arguments (args : List Expr) (ts : List Ty) :
    (∃ ds, Args p w args ts ds) ↔ args.length = ts.length ∧ Discovery.Each (Accepts p w) args ts := by
  induction args generalizing ts with
  | nil =>
    cases ts with
    | nil => simp [nil,Discovery.Each]
    | cons _ _ => exact iff_of_false (fun ⟨_,h⟩ => by cases h) (by simp)
  | cons x xs ih =>
    cases ts with
    | nil => exact iff_of_false (fun ⟨_,h⟩ => by cases h) (by simp)
    | cons t ts =>
      have push : Discovery.Each (Accepts p w) (x::xs) (t::ts) ↔ Accepts p w x t ∧ Discovery.Each (Accepts p w) xs ts :=
        by simp [Discovery.Each]
      rw [push]
      simp only [List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨_,h⟩
        obtain ⟨_,_,head,tail,_⟩ := cons.mp h
        have total := (ih ts).mp ⟨_,tail⟩
        exact ⟨total.1,⟨_,head⟩,total.2⟩
      · rintro ⟨length,⟨_,value⟩,rest⟩
        obtain ⟨_,tail⟩ := (ih ts).mpr ⟨length,rest⟩
        exact ⟨_,.cons value tail⟩

theorem each_change {xs : List Expr} (elements : ∀ x ∈ xs, ∀ t : Ty, rule x t ↔ pred x t) (ts : List Ty) :
    Discovery.Each rule xs ts ↔ Discovery.Each pred xs ts := by
  unfold Discovery.Each
  constructor
  · intro all pair mem
    exact (elements _ (List.of_mem_zip mem).1 _).mp (all pair mem)
  · intro all pair mem
    exact (elements _ (List.of_mem_zip mem).1 _).mpr (all pair mem)

end ViveProofs.Inference.Bodies.Declarations
