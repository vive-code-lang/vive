-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Blocking

namespace ViveProofs.Scheduling.Admission.Dynamic.External

open Vive.Compiler.Correspondence.Lexical.SmallStep
open Vive.Analysis (Infinite)

namespace Agreement

variable {one two : Dispatch ι ω} {permit : Offers ι}

def Same (permit : Offers ι) (one two : Dispatch ι ω) :=
  ∀ {env req args s child t}, permit env req args → (one env req args s child t ↔ two env req args s child t)

theorem tick (law : Same permit one two) (safe : Safe permit r c s) (a : Tick one c s x t) : Tick two c s x t := by
  induction a with
  | request ask => cases safe with
    | request ok _ => exact .request ((law ok).mp ask)
  | enter _ ih => cases safe with
    | seq before _ => exact .enter (ih before)
  | loop => exact .loop
  | resume => exact .resume

def EqualFrom (one two : Dispatch ι ω) (src : Code ι α) (state : ω) :=
  ∀ {c s d t}, Path one src state c s → (Tick one c s d t ↔ Tick two c s d t)

private theorem first (eq : EqualFrom one two c s) : Tick one c s d t ↔ Tick two c s d t := eq (d := d) (t := t) .refl

theorem tail (eq : EqualFrom one two c s) (t : Tick one c s d u) : EqualFrom one two d u :=
  fun xs => eq (.cons t xs)

theorem carry (eq : EqualFrom one two c s) (r : Path one c s d t) : Path two c s d t := by
  induction r with
  | refl => exact .refl
  | cons h _ ih => exact .cons ((first eq).mp h) (ih (tail eq h))

theorem restore (eq : EqualFrom one two c s) (r : Path two c s d t) : Path one c s d t := by
  induction r with
  | refl => exact .refl
  | cons h _ ih =>
    have take_ := (first eq).mpr h
    exact .cons take_ (ih (tail eq take_))

theorem paths (eq : EqualFrom one two c s) : Path one c s d t ↔ Path two c s d t := ⟨carry eq,restore eq⟩

theorem symm (eq : EqualFrom one two c s) : EqualFrom two one c s := fun path => (eq (restore eq path)).symm

theorem forever (eq : EqualFrom one two c s) (inf : Endless one c s) : Endless two c s := by
  obtain ⟨f,start_,edges⟩ := inf
  have reached : ∀ i, Path one c s (f i).1 (f i).2 := by
    intro i
    induction i with
    | zero => rw [start_]; exact .refl
    | succ i ih => exact ih.trans (.cons (edges i) .refl)
  exact ⟨f,start_,fun i => (eq (reached i)).mp (edges i)⟩

theorem infinite (eq : EqualFrom one two c s) : Endless one c s ↔ Endless two c s :=
  ⟨forever eq,forever (symm eq)⟩

theorem stall (eq : EqualFrom one two c s) (h : Stalls one c s) : Stalls two c s := by
  obtain ⟨x,z,reach,no⟩ := h
  refine ⟨x,z,carry eq reach,fun ok => no ?_⟩
  rcases ok with ret | ⟨d,t,step⟩
  · exact .inl ret
  · exact .inr ⟨d,t,(eq reach).mpr step⟩

theorem stalled (eq : EqualFrom one two c s) : Stalls one c s ↔ Stalls two c s :=
  ⟨stall eq,stall (symm eq)⟩

end Agreement

end ViveProofs.Scheduling.Admission.Dynamic.External
