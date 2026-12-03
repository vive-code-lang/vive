-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Interface
import ViveProofs.Json.Object
import ViveProofs.Surface.Rewrite.Arrays

/-! The public contract uses the declaration's optional bound. In
    particular an empty annotation is a present JSON array. -/
namespace ViveProofs.Effects.Api
open Vive.Surface
open Driver (Interface apiSignature originFields)
open ViveProofs.Surface.Rewrite (Paired Ordered)
open ViveProofs.Json (Object field? get_set)

abbrev Functions := Array (String × CheckedFunction)
abbrev Definitions := Array (String × Lean.Json)

def encoded (bound : Option (Array Token)) := bound.map fun ts => Lean.toJson (ts.map (·.text))

def Correct (f : CheckedFunction) (j : Lean.Json) :=
  Object j ∧ field? j "effects" = encoded (Vive.Surface.Effects.annotation f)

theorem Correct.set (ok : Correct f j) (other : key ≠ "effects") : Correct f (j.setObjVal! key value) := by
  refine ⟨ok.1.set _ _,?_⟩
  rw [get_set ok.1,if_neg (Ne.symm other),ok.2]

theorem signature (env fn) : Correct fn (apiSignature env fn) := by
  unfold apiSignature Driver.json
  refine ⟨Json.object _,?_⟩
  rw [Json.get]
  unfold originFields
  dsimp only
  split <;> cases Vive.Surface.Effects.annotation fn <;> rfl

def Corresponds (x : String × CheckedFunction) (y : String × Lean.Json) := y.1 = x.1 ∧ Correct x.2 y.2

private abbrev State := MProd Definitions (Std.HashSet String)

private theorem sequence {act : String × CheckedFunction → State → Id (ForInStep State)}
    (rows : Functions) (one : ∀ x s, ∃ next j, act x s = .yield next ∧ next.1 = s.1.push (x.1,j) ∧ Correct x.2 j) :
    Paired Corresponds rows (Id.run (forIn rows (⟨#[],{}⟩ : State) act)).1 := by
  have records (xs : List (String × CheckedFunction)) (init : State) :
      ∃ ys, (Id.run (forIn xs init act)).1.toList = init.1.toList ++ ys ∧ Ordered Corresponds xs ys := by
    induction xs generalizing init with
    | nil => exact ⟨[],by simp [Id.run],by simp [Ordered]⟩
    | cons x xs ih =>
      obtain ⟨next,j,step,eq,ok⟩ := one x init
      rw [List.forIn_cons,step]
      obtain ⟨ys,output,pairs⟩ := ih next
      refine ⟨(x.1,j)::ys,?_,Ordered.cons.mpr ⟨⟨rfl,ok⟩,pairs⟩⟩
      change (Id.run (forIn xs next act)).1.toList = _
      rw [output,eq]
      simp
  rw [←Array.forIn_toList]
  obtain ⟨ys,eq,pairs⟩ := records rows.toList ⟨#[],{}⟩
  simp only [Array.toList_empty,List.nil_append] at eq
  rw [←eq] at pairs
  simpa using pairs.arrays

set_option maxHeartbeats 1000000 in
theorem definitions (i : Interface) (fs) : Paired Corresponds fs (i.definitions fs).1 := by
  unfold Interface.definitions
  dsimp only
  apply sequence fs
  rintro ⟨n,f⟩ s
  dsimp only
  split <;> dsimp only [Bind.bind,Pure.pure] <;> split <;> split
  all_goals refine ⟨_,_,rfl,rfl,?_⟩
  all_goals repeat' first | exact signature _ _ | apply Correct.set | decide

end ViveProofs.Effects.Api
