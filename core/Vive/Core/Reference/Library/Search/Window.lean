-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Search.Query
import Vive.Core.Reference.Library.Adapter.Proof
import Vive.Core.Span

/-! Half-open query windows selected from a possibly shifted parent.
    Sorting is required only within the selected span. -/
namespace Vive.Core.Reference.Library.Search.Window
open Machine

def project (parent : Words) (first last : UInt64) : Option Words :=
  if first ≤ last then Span.project parent first.toNat (last.toNat - first.toNat) else none

theorem opens (parent : Words) (first last : UInt64) :
    (project parent first last).isSome ↔ first.toNat ≤ last.toNat ∧ last.toNat ≤ parent.size := by
  unfold project
  by_cases h : first ≤ last
  · have le := UInt64.le_iff_toNat_le.mp h
    simp [h,Span.project,le]
  · have lt : ¬first.toNat ≤ last.toNat := by rwa [← UInt64.le_iff_toNat_le]
    simp [h,lt]

theorem projected (selected : project parent first last = some child) :
    first ≤ last ∧ last.toNat ≤ parent.size ∧
      Span.project parent first.toNat (last-first).toNat = some child := by
  have ⟨ord,inside⟩ := (opens parent first last).mp (by simp [selected])
  have le := UInt64.le_iff_toNat_le.mpr ord
  exact ⟨le,inside,by simpa [project,le,UInt64.toNat_sub_of_le _ _ le] using selected⟩

theorem extent (selected : project parent first last = some child) :
    child.array = parent.array ∧ child.start = parent.start + first.toNat ∧
    child.stop = parent.start + last.toNat ∧ child.size = last.toNat - first.toNat := by
  obtain ⟨ord,_,made⟩ := projected selected
  have h := UInt64.le_iff_toNat_le.mp ord
  rw [UInt64.toNat_sub_of_le _ _ ord] at made
  unfold Span.project at made
  split at made
  · cases made
    simp only [Subarray.size,true_and]
    omega
  · contradiction

theorem read (selected : project parent first last = some child) (i : Nat) :
    child[i]? = if i < last.toNat-first.toNat then parent[first.toNat+i]? else none := by
  obtain ⟨ord,_,made⟩ := projected selected
  rw [UInt64.toNat_sub_of_le _ _ ord] at made
  exact Span.read_project made i

theorem representable (selected : project parent first last = some child) : fits child := by
  have := (extent selected).2.2.2
  have lt : last.toNat < UInt64.size := UInt64.toNat_lt _
  unfold fits
  omega

theorem relative (selected : project parent first last = some child) (sorted : Sorted child)
    (inside : i < last.toNat - first.toNat) :
    parent[first.toNat+i]? = some key ↔ lower child key ≤ i ∧ i < upper child key := by
  rw [←member_iff sorted key i,read selected,if_pos inside]

theorem zero_width (selected : project parent first first = some child) (key : UInt64) :
    lower child key = 0 ∧ upper child key = 0 := by
  have h := (extent selected).2.2.2
  have empty_ : child.size = 0 := by omega
  exact ⟨empty .lower empty_ key,empty .upper empty_ key⟩

/-- The caller describes the role of each public parameter. -/
inductive Parameter where
  | parent | first | last | key
  deriving DecidableEq, Repr

def Parameter.ty : Parameter → Ty | .parent => .span | _ => .word

def Parameter.value (parent : Words) (first last key : UInt64) : Parameter → Option Value
  | .parent => words parent
  | .first => word first
  | .last => word last
  | .key => word key

abbrev Order := List Parameter

def order : Order := [.parent,.first,.last,.key]

def signature (proc : CheckedProc) (q : Query) (params : Order) :=
  proc.decl.args.map (fun s => (s.ty,s.live)) =
    params.map (fun r => (r.ty,true)) ++ List.replicate q.fields (.word,false)

instance (proc : CheckedProc) (q : Query) (params : Order) : Decidable (signature proc q params) := by
  unfold signature; infer_instance

def arguments (params : Order) (parent : Words) (first last key : UInt64) :=
  (params.map (Parameter.value parent first last key)).toArray

def inputs (params : Order) (q : Query) (parent : Words) (first last key : UInt64) : Slots :=
  arguments params parent first last key ++ Array.replicate q.fields none

def outputs (params : Order) (q : Query) (parent child : Words) (first last key : UInt64) : Slots :=
  arguments params parent first last key ++ ((q.payload child key).map word).toArray

structure Certificate (p : Checked) (proc : CheckedProc) (q : Query) (params : Order) where
  signature : signature proc q params
  steps : Nat
  success : ∀ (parent child : Words), fits parent → Sorted child → ∀ (key first last : UInt64),
    project parent first last = some child → ∀ (policy : RunPolicy) (mem : Memory),
    Returns p policy steps (frame proc (inputs params q parent first last key)) mem
      true (outputs params q parent child first last key) mem
  refused : ∀ (parent : Words), fits parent → ∀ (key first last : UInt64), project parent first last = none →
    ∀ (policy : RunPolicy) (mem : Memory),
    let args := inputs params q parent first last key
    Returns p policy steps (frame proc args) mem false args mem ∧ Adapter.Preflight policy (frame proc args) mem

end Vive.Core.Reference.Library.Search.Window
