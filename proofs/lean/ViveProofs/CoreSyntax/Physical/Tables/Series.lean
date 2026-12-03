-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Entry
import ViveProofs.CoreSyntax.Types.Expression

/-! An ordered sequence of lexical items contributes one possibly
    empty slice per item. The same law handles tokens in one row
    and rows in a table. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Types (Each)
open Vive.Core (Result)
open Vive.Core.TableSpec (maxCount)

def Series (p : α → List UInt64 → Prop) (xs : List α) (values : List UInt64) :=
  ∃ chunks, Each p xs chunks ∧ chunks.flatten = values

theorem Series.nil : Series p [] [] := ⟨[],.nil,rfl⟩

theorem Series.cons {p : α → List UInt64 → Prop} (first : p x a) (more : Series p xs b) : Series p (x::xs) (a ++ b) :=
  let ⟨chunks,h,e⟩ := more
  ⟨a::chunks,.cons first h,congrArg (a ++ ·) e⟩

theorem Series.split (s : Series p (x::xs) ns) : ∃ a b, p x a ∧ Series p xs b ∧ ns = a ++ b := by
  obtain ⟨chunks,h,rfl⟩ := s
  cases h with
  | cons first tail => exact ⟨_,_,first,⟨_,tail,rfl⟩,rfl⟩

theorem Series.member (s : Series p xs vals) (m : x ∈ xs) : ∃ vs, p x vs := by
  obtain ⟨_,h,_⟩ := s
  obtain ⟨vs,_,val⟩ := h.left m
  exact ⟨vs,val⟩

theorem Series.value (s : Series p xs vals) (m : v ∈ vals) : ∃ x ∈ xs, ∃ vs, p x vs ∧ v ∈ vs := by
  obtain ⟨parts,h,rfl⟩ := s
  obtain ⟨vs,m,mm⟩ := List.mem_flatten.mp m
  obtain ⟨x,idx,read⟩ := h.right m
  exact ⟨x,idx,vs,read,mm⟩

def Accept (p : List UInt64 → Prop) (data out : Array UInt64) :=
  ∃ vs, p vs ∧ data.size + vs.length ≤ maxCount ∧ out = append data vs

@[simp] theorem append_twice : append (append data a) b = append data (a ++ b) := by simp [append]

theorem fold {p : α → List UInt64 → Prop} {f : Array UInt64 → α → Result (Array UInt64)}
    (step : ∀ x data next, data.size ≤ maxCount → (f data x = .ok next ↔ Accept (p x) data next))
    (xs : List α) (init : data.size ≤ maxCount) :
    xs.foldlM f data = .ok out ↔ Accept (Series p xs) data out := by
  induction xs generalizing data with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨[],.nil,by simpa using init,by simp [append]⟩
    · rintro ⟨_,⟨_,none,rfl⟩,_,rfl⟩
      cases none
      simp [append,pure,Except.pure]
  | cons x xs ih =>
    rw [List.foldlM_cons,Header.bind_iff]
    constructor
    · rintro ⟨next,head,tail⟩
      obtain ⟨a,h,size,rfl⟩ := (step _ _ _ init).mp head
      obtain ⟨b,k,room,eq⟩ := (ih (by simpa using size)).mp tail
      exact ⟨a ++ b,.cons h k,by simpa [Nat.add_assoc] using room,by simpa using eq⟩
    · rintro ⟨_,items,room,out⟩
      obtain ⟨a,b,h,k,rfl⟩ := items.split
      have bound : data.size + a.length ≤ maxCount := by rw [List.length_append] at room; omega
      have next : (append data a).size ≤ maxCount := by simpa using bound
      refine ⟨append data a,(step _ _ _ init).mpr ⟨_,h,bound,rfl⟩,(ih next).mpr ?_⟩
      exact ⟨b,k,by simpa [Nat.add_assoc] using room,by simpa using out⟩

end ViveProofs.CoreSyntax.Physical.Tables
