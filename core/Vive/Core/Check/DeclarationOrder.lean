-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth
import Vive.Core.IR.TypeTraversal
import Vive.Core.Check.Inline
import Vive.ControlFlow.Levels

/-! Order original nominal declarations by their dependency levels.
    For recursive storage, only inline prerequisites determine a level.
    Both analyses produce ranks, leaving the declaration rows intact. -/
namespace Vive.Core.Check

def recordDeps : Ty → List String
  | .named n args => n :: args.flatMap recordDeps
  | .view _ e | .array _ e | .arrayPrefix _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e | .slice e => recordDeps e
  | _ => []

/-- The level of a declaration follows its deepest prerequisite. -/
def dependencyLevels (records : List Record) : Option (Array Nat) :=
  let rows := records.toArray
  let ids := Std.HashMap.ofList ((records.map (·.name)).zipIdx)
  ControlFlow.Levels.solve (fun i => rows[i]!.fields.flatMap (fun f => recordDeps f.ty)) (fun n => ids[n]?) rows.size

def fieldInstances (records : Std.HashMap String Record) (caller : String) (edges : List TypeGrowth.Edge) (t : Ty) :=
  t.foldNamed (fun es name args =>
    TypeGrowth.add es caller name ((records[name]?.map Record.params).getD []) args) edges

private def recordGrowthError (names : Std.HashMap String Record) (e : TypeGrowth.Edge) : String := Id.run do
  let detail := TypeGrowth.why e
  let some r := names[e.src.1]? | return detail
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

private theorem largest (rs : List Nat) (start : Nat) :
    start ≤ rs.foldl max start ∧ ∀ x ∈ rs, x ≤ rs.foldl max start := by
  induction rs generalizing start with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨atLeast, items⟩ := ih (max start n)
    exact ⟨Nat.le_trans (Nat.le_max_left ..) atLeast, List.forall_mem_cons.mpr ⟨Nat.le_trans (Nat.le_max_right ..) atLeast, items⟩⟩

private theorem levelBound (rs : Array Nat) (i : Nat) : rs[i]! ≤ rs.foldl max 0 := by
  by_cases h : i < rs.size
  · rw [getElem!_pos rs i h, ←Array.foldl_toList]
    exact (largest rs.toList 0).2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem h))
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
def orderRecords (records : List Record) (names : Std.HashMap String Record) : Result (List Record) := do
  let rank ← if let some rank := dependencyLevels records then pure rank else do
    let rank ← Inline.levels records
    let edges := records.foldl (fun acc r =>
      r.fields.foldl (fun acc f => fieldInstances names r.name acc f.ty) acc) []
    TypeGrowth.check edges (recordGrowthError names)
    pure rank
  return byLevel records rank

theorem orderRecords_perm (ok : orderRecords records names = .ok sorted) : sorted.Perm records := by
  unfold orderRecords at ok
  split at ok <;> repeat' obtain ⟨_, _, ok⟩ := Result.bind_ok ok
  all_goals cases ok; exact byLevel_perm _ _

end Vive.Core.Check
