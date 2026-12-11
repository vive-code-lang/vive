-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Delta.Calls
import Vive.Core.Typing.Signature

namespace Vive.Core.Typing

/-- Formal origins are looked up within the argument prefix. A
    product origin belongs to a scoped position. -/
structure InputLaw (rs : List Record) (d : Proc) (s : Slot) : Prop where
  retained : s.ty.isBorrowed → s.origins = none → d.liveOnExit true s ∧ d.liveOnExit false s
  names : ∀ n ∈ s.roots, n ∈ d.args.map (·.name)
  product : s.ty.scopedRoots? rs = none → s.productRoots? = none
  position : (s.ty.scopedRoots? rs).isSome → s.exactRoot?.isSome ∨ s.productRoots?.isSome
  bare : s.ty.scopedRoots? rs = none → s.origins.isSome → s.ty.isBorrowed

def Described (rs : List Record) (d : Proc) := ∀ s ∈ d.args, InputLaw rs d s

theorem Described.retained (h : Described rs d) : Retained d := fun s mem => (h s mem).retained

theorem RootsMatch.position (match_ : RootsMatch g s) (anchored : (s.ty.scopedRoots? g.records).isSome) :
    s.exactRoot?.isSome ∨ s.productRoots?.isSome := by
  unfold RootsMatch at match_
  cases eq : s.ty.scopedRoots? g.records with
  | none => simp [eq] at anchored
  | some t =>
    simp only [eq] at match_
    cases t <;> obtain ⟨_,hit,_⟩ := match_ <;> simp [hit]

theorem Signature.described (h : Signature (env p d plan)) : Described p.records d := by
  intro s mem
  obtain ⟨j,inside,found⟩ := List.getElem_of_mem mem
  have hit : (s,j) ∈ (env p d plan).slots.toList.zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    simp [env,Proc.slots,List.getElem?_append_left inside,inside,found]
  obtain ⟨_,_,_,_,_,_,_,slots⟩ := h
  obtain ⟨_,match_,_,args⟩ := slots _ hit
  simp only [env,inside,↓reduceIte] at args
  constructor
  · intro borrowed bare
    obtain ⟨_,yes,no⟩ := args.1 ⟨borrowed,by rw [bare]; rfl⟩
    simpa [Proc.liveOnExit] using And.intro yes no
  · intro n named
    obtain ⟨t,formal,eq,_⟩ := args.2 _ named
    exact List.mem_map.mpr ⟨t,formal,eq⟩
  · intro plain
    unfold RootsMatch at match_
    simp only [env,plain] at match_
    cases o : s.origins
    · simp [Slot.productRoots?,o]
    exact Option.isNone_iff_eq_none.mp (match_ (by simp [o])).2.2.1
  · exact match_.position
  intro plain named
  unfold RootsMatch at match_
  simp only [env,plain] at match_
  have loan := (match_ named).1
  cases t : s.ty <;> rw [t] at loan <;> first | rfl | contradiction

end Vive.Core.Typing

