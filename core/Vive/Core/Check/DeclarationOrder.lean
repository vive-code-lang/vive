-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth
import Vive.Core.IR.TypeTraversal
import Vive.Core.Check.Inline
import Vive.ControlFlow.Levels

/-! Order original nominal declarations by their dependency levels.
    For recursive storage, only inline prerequisites determine a level.
    Both analyses produce ranks, leaving the declaration rows intact. -/
namespace Vive.Core.Check

abbrev collectDeps := Ty.foldNamed (fun (ns : List String) n _ => n :: ns)

def recordDeps (t : Ty) := (collectDeps [] t).reverse

/-- Accumulate across all fields and restore source order once. -/
def prerequisites (r : Record) :=
  (r.fields.foldl (fun ns f => collectDeps ns f.ty) []).reverse

/-- The level of a declaration follows its deepest prerequisite. -/
def dependencyLevels (records : List Record) : Option (Array Nat) :=
  let rows := records.toArray
  let ids := Std.HashMap.ofList ((records.map (·.name)).zipIdx)
  ControlFlow.Levels.solve (fun i => prerequisites rows[i]!) (fun n => ids[n]?) rows.size

@[inline] def fieldInstances (records : String → Option Record) (caller : String) (edges : List TypeGrowth.Edge) (t : Ty) :=
  t.foldNamed (fun es name args =>
    match args with
    | [] => es
    | _ => TypeGrowth.add es caller name (((records name).map Record.params).getD []) args) edges

namespace NominalGrowth

abbrev Records := String → Option Record

/-- Edges are prepended as fields are visited in declaration order. -/
@[inline] def edges (rs : List Record) (ns : Records) := rs.foldl (fun acc r =>
  r.fields.foldl (fun acc f => fieldInstances ns r.name acc f.ty) acc) []

end NominalGrowth

private def recordGrowthError (names : String → Option Record) (e : TypeGrowth.Edge) : String := Id.run do
  let detail := TypeGrowth.why e
  let some r := names e.src.1 | return detail
  let some field := r.fields.find? fun f => (fieldInstances names r.name [] f.ty).contains e | return detail
  let issue := s!"{detail} in field '{r.name}.{field.name}'"
  return field.location.elim issue fun loc => s!"{loc}: {issue}"

private def grouped (rank : Array Nat) (rows : List (Record × Nat)) (levels : Array (List Record)) :=
  (rows.foldl (fun levels (r,i) => levels.modify rank[i]! (r :: ·)) levels).toList.flatMap List.reverse

/-- Within a level, retain the original declarations in source order. -/
private def byLevel (records : List Record) (rank : Array Nat) : List Record :=
  let depth := rank.foldl max 0
  if depth == 0 then records
  else grouped rank records.zipIdx (Array.replicate (depth+1) [])

theorem levelBound (rs : Array Nat) (i : Nat) : rs[i]! ≤ rs.foldl max 0 := by
  by_cases h : i < rs.size
  · rw [getElem!_pos rs i h, ←Array.foldl_toList]
    exact List.le_max?_getD_of_mem (k := 0) (List.mem_cons_of_mem 0 (Array.mem_toList.mpr (Array.getElem_mem h)))
  · rw [getElem!_neg rs i h]
    exact Nat.zero_le _

private theorem inserted (levels : List (List α)) (h : i < levels.length) (x : α) :
    ((levels.modify i (x :: ·)).flatMap List.reverse).Perm (x :: levels.flatMap List.reverse) := by
  induction levels generalizing i with
  | nil => simp at h
  | cons row rows ih =>
    cases i with
    | zero => simp [List.append_assoc]
    | succ i =>
      have rest := ih (i := i) (by simpa using h)
      exact (List.Perm.append_left row.reverse rest).trans List.perm_middle

private theorem grouped_perm (rank : Array Nat) (rows : List (Record × Nat)) (levels : Array (List Record))
    (room : rank.foldl max 0 < levels.size) :
    (grouped rank rows levels).Perm (rows.map Prod.fst ++ levels.toList.flatMap List.reverse) := by
  induction rows generalizing levels with
  | nil => exact List.Perm.refl _
  | cons pair rest ih =>
    obtain ⟨item, i⟩ := pair
    have within : rank[i]! < levels.toList.length := Nat.lt_of_le_of_lt (levelBound rank i) room
    apply (ih (levels.modify rank[i]! (item :: ·)) (by simpa)).trans
    rw [Array.toList_modify]
    exact (List.Perm.append_left _ (inserted levels.toList within item)).trans List.perm_middle

private theorem byLevel_perm (records : List Record) (rank : Array Nat) :
    (byLevel records rank).Perm records := by
  simp only [byLevel]
  split
  · exact List.Perm.refl _
  · simpa [List.flatMap_replicate] using grouped_perm rank records.zipIdx (Array.replicate (rank.foldl max 0 + 1) []) (by simp)

/-- Acyclic declarations need only the direct dependency analysis. An
ownership cycle also requires bounded layout and specialization growth. -/
def orderRecords (records : List Record) (names : String → Option Record) : Result (List Record) := do
  let rank ← if let some rank := dependencyLevels records then pure rank else do
    let rank ← Inline.levels records
    TypeGrowth.check (NominalGrowth.edges records names) (recordGrowthError names)
    pure rank
  return byLevel records rank

theorem orderRecords_perm (ok : orderRecords records names = .ok sorted) : sorted.Perm records := by
  unfold orderRecords at ok
  split at ok <;> repeat' obtain ⟨_, _, ok⟩ := Result.bind_ok ok
  all_goals cases ok; exact byLevel_perm _ _

end Vive.Core.Check
