-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Permutation.Ranges
import ViveProofs.Inference.Bodies.Conversions.Permutation.Width
import ViveProofs.Inference.Bodies.Conversions.Groups.Table

/-! The possible hint vectors of one procedure are
    obtained by projecting the raw worlds that type
    every body. This projection commutes with
    selecting defaults at the group's positions. -/
namespace ViveProofs.Inference.Bodies.Conversions.Permutation
open Vive.Surface Vive.Surface.Elaboration Unification

open Groups (Law Joint)

def each (rule : Law) (ws : List Work) (w : World) := ∀ a ∈ ws, ∃ hs ds, rule a w hs ds

def covered (p : World → Prop) (rule : Law) (ws : List Work) := ∀ w, p w → each rule ws w

def choices (p : World → Prop) (rule : Law) (w : Work) (hs : Hints) := ∃ v ds, p v ∧ rule w v hs ds
def pool (p : World → Prop) (rule : Law) (ws : List Work) (hs : Hints) := ∃ v ds, p v ∧ Joint rule v ws hs ds

def split (p : World → Prop) (rule : Law) (a : Work) (xs : List Work) (l r : Hints) :=
  ∃ v ds us, p v ∧ rule a v l ds ∧ Joint rule v xs r us

theorem decomposition : pool p rule (a::xs) = merged (split p rule a xs) := by
  funext h; apply propext
  constructor
  · rintro ⟨v,_,w,j⟩
    cases j with | cons one more => exact ⟨_,_,⟨v,_,_,w,one,more⟩,rfl⟩
  · rintro ⟨_,_,⟨v,_,_,w,x,y⟩,rfl⟩; exact ⟨v,_,w,.cons x y⟩

theorem left (h : covered p rule (a::xs)) : first (split p rule a xs) = choices p rule a := by
  funext l; apply propext
  constructor
  · rintro ⟨_,v,_,_,w,x,_⟩;exact ⟨v,_,w,x⟩
  · rintro ⟨v,_,w,x⟩
    obtain ⟨_,_,rest⟩ := Groups.all.mpr (fun b mem => h v w b (.tail _ mem))
    exact ⟨_,v,_,_,w,x,rest⟩

theorem right (h : covered p rule (a::xs)) : second (split p rule a xs) = pool p rule xs := by
  funext r; apply propext
  constructor
  · rintro ⟨_,v,_,_,w,_,x⟩;exact ⟨v,_,w,x⟩
  · rintro ⟨v,_,w,x⟩
    obtain ⟨_,_,one⟩ := h v w a (.head _)
    exact ⟨_,v,_,_,w,one,x⟩

theorem individual (h : covered p rule (a::xs)) (reg : Regular rule) (one : rule a w l ds) :
    Selects (pool p rule (a::xs)) (l++r) ↔ Selects (choices p rule a) l ∧ Selects (pool p rule xs) r := by
  have common : hasWidth (split p rule a xs) l.length := by
    rintro _ _ ⟨_,_,_,_,entry,_⟩
    exact (reg.size entry one).1
  rw [decomposition,split_iff common,left h,right h]

def chosen (p : World → Prop) (rule : Law) : Law :=
  fun a w hs ds => rule a w hs ds ∧ Selects (choices p rule a) hs

theorem parts (h : covered p rule ws) (reg : Regular rule) :
    Joint (chosen p rule) w ws hs ds ↔ Joint rule w ws hs ds ∧ Selects (pool p rule ws) hs := by
  induction ws generalizing hs ds with
  | nil => simp [Groups.empty,Selects]; rintro _ rfl; simp
  | cons a ws ih =>
    have more : covered p rule ws := fun v mem b hit => h v mem b (.tail _ hit)
    constructor
    · intro all_
      obtain ⟨_,_,_,_,⟨first_,select⟩,tail,rfl,rfl⟩ := Groups.cons.mp all_
      obtain ⟨rest,sel⟩ := (ih more).mp tail
      exact ⟨.cons first_ rest,(individual h reg first_).mpr ⟨select,sel⟩⟩
    · rintro ⟨full,sel⟩
      obtain ⟨_,_,_,_,first_,rest,rfl,rfl⟩ := Groups.cons.mp full
      obtain ⟨front_,back_⟩ := (individual h reg first_).mp sel
      exact .cons ⟨first_,front_⟩ ((ih more).mpr ⟨rest,back_⟩)

end ViveProofs.Inference.Bodies.Conversions.Permutation
