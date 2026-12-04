-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Object.Selection
import ViveProofs.CoreSyntax.StorageOp.Nominals

/-! The typed frontend accepts only power-of-two declared
    alignments. Every finite object description in its record
    environment therefore has recursively positive alignments. -/
namespace ViveProofs.CoreSyntax.StorageOp.Object
open Vive.Core
open Vive.Core.Reference
open ObjectShape (describes)
open ObjectCodec (aligned)

def Positive (rs : List Record) := ∀ r ∈ rs, 0 < r.alignment.getD 1

theorem positive (h : Vive.Frontend.declarations ms = .ok out) : Positive out.program.records := by
  obtain ⟨_,scope⟩ := Physical.Nominal.collection h
  intro r m
  obtain ⟨_,_,_,_,_,_,read⟩ := scope.member_iff.mp m
  cases e : r.alignment with
  | none => decide
  | some n =>
    obtain ⟨_,_,_,_,_,k,rfl⟩ := read.alignment e
    exact Nat.two_pow_pos k

theorem alignment (table : Positive rs) (ok : describes rs obj t) : aligned obj := by
  rw [describes.eq_def] at ok
  split at ok <;> try contradiction
  · rw [aligned]
  · rw [aligned]
    exact alignment table (Bool.and_eq_true_iff.mp ok).2
  · rename_i a fs name args
    cases found : rs.find? (·.name == name) <;> simp only [found,Option.any_none,Option.any_some] at ok
    · contradiction
    rename_i r
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
    obtain ⟨⟨⟨_,eq⟩,len⟩,children⟩ := ok
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨by rw [eq]; exact table r (List.mem_of_find?_eq_some found),?_⟩
    intro f m
    obtain ⟨i,inside,get⟩ := List.mem_iff_getElem.mp m
    let ts := (r.fieldsAt args).map (·.ty)
    have bound : i < ts.length := by rw [←len]; simpa using inside
    have pair : (f,ts[i]) ∈ fs.attach.zip ts :=
      ObjectCodec.paired.mpr ⟨i,List.getElem?_eq_some_iff.mpr ⟨inside,get⟩,getElem?_pos ts i bound⟩
    exact alignment table (children _ pair)
termination_by sizeOf obj
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp_all; omega

end ViveProofs.CoreSyntax.StorageOp.Object
