-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Recipes
import ViveProofs.Packages.Enumeration

/-! Native plans assemble worker objects followed by host adapters.
    Each successful adapter has an external symbol distinct from every
    previously assigned symbol. Its read set follows the same order. -/
namespace ViveProofs.Packages.Units
open Vive.Core Vive.Compiler.Package

abbrev Row := Recipe × UnitReads

def label (pair : Row) := pair.1.symbol
def uses (pair : Row) := (label pair,pair.2)
def Compatible (old new : Row) := new.1.host = true → new.1.symbol ≠ old.1.symbol

structure History (rows : List Row) (out : Units) : Prop where
  recipes : out.recipes = rows.reverse.map Prod.fst
  used : out.uses = rows.reverse.map uses
  symbols : ∀ n, n ∈ out.symbols ↔ ∃ row ∈ rows, label row = n
  compatible : rows.Pairwise Compatible

theorem empty : History [] {} := by constructor <;> simp

variable {items : List α} {make : α → Result Row} {prior : List Row} {start out : Units}

private theorem available (ready : History prior start) (row : Row) :
    ¬(row.1.host && start.symbols.contains row.1.symbol) ↔ ∀ old ∈ prior, Compatible old row := by
  simp only [Bool.and_eq_true,←Std.HashSet.mem_iff_contains,ready.symbols,Compatible,label]
  constructor
  · exact fun no old hit host eq => no ⟨host,old,hit,eq.symm⟩
  · exact fun ok ⟨host,old,hit,eq⟩ => ok old hit host eq.symm

theorem History.add (ready : History prior start) (ran : start.add r u = .ok out) :
    History (prior ++ [(r,u)]) out := by
  unfold Vive.Compiler.Package.Units.add at ran
  split at ran
  · contradiction
  · rename_i ok
    cases ran
    constructor
    · simp [ready.recipes]
    · simp [ready.used,uses,label]
    · intro n
      simp [Std.HashSet.mem_insert,ready.symbols,label,or_and_right,exists_or,or_comm]
    · apply List.pairwise_append.mpr
      exact ⟨ready.compatible,by simp,by simpa using (available ready (r,u)).mp ok⟩

private theorem extend (h : History prior start) (ok : ∀ old ∈ prior, Compatible old row) :
    ∃ out, start.add row.1 row.2 = .ok out := by
  simp only [Vive.Compiler.Package.Units.add,(available h row).mpr ok,↓reduceIte]
  exact ⟨_,rfl⟩

private theorem step (x : α) (xs : List α) (make : α → Result Row) :
    start.emit (x::xs) make = (do
      let (r,u) ← make x
      let next ← start.add r u
      next.emit xs make) := by
  unfold Vive.Compiler.Package.Units.emit
  rw [List.foldlM_cons,bind_assoc]

theorem emitted (history : History prior start) (hit : start.emit items make = .ok out) :
    ∃ rows, items.mapM make = .ok rows ∧ History (prior ++ rows) out := by
  induction items generalizing start prior with
  | nil => cases hit; exact ⟨[],rfl,by simpa⟩
  | cons x xs ih =>
    rw [step] at hit
    obtain ⟨⟨r,u⟩,first,more⟩ := Result.bind_ok hit
    obtain ⟨next,added,rest⟩ := Result.bind_ok more
    obtain ⟨rows,mapped,filled⟩ := ih (history.add added) rest
    refine ⟨(r,u) :: rows,?_,by simpa using filled⟩
    rw [List.mapM_cons,first,mapped]; rfl

theorem emit (history : History prior start) (made : items.mapM make = .ok rows)
    (ok : (prior ++ rows).Pairwise Compatible) :
    ∃ out, start.emit items make = .ok out ∧ History (prior ++ rows) out := by
  induction items generalizing start prior rows with
  | nil => cases made; exact ⟨start,rfl,by simpa⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at made
    obtain ⟨⟨r,u⟩,first,more⟩ := Result.bind_ok made
    obtain ⟨tail,rest,done⟩ := Result.bind_ok more
    cases done
    obtain ⟨next,added⟩ := extend history (row := (r,u)) (fun old hit =>
      (List.pairwise_append.mp ok).2.2 old hit (r,u) (by simp))
    obtain ⟨out,hit,filled⟩ := ih (history.add added) rest (by simpa using ok)
    refine ⟨out,?_,by simpa using filled⟩
    rw [step,first]
    change (start.add r u >>= fun t => t.emit xs make) = _
    rw [added]; exact hit

end ViveProofs.Packages.Units
