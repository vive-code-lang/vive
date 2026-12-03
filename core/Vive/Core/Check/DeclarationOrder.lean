-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth

/-! Order original nominal declarations by their dependency levels.
    For recursive storage, only inline prerequisites determine a level.
    Both analyses produce ranks, leaving the declaration rows intact. -/
namespace Vive.Core.Check

private partial def recordDeps : Ty → List String
  | .named n args => n :: args.flatMap recordDeps
  | .view _ e | .array _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e | .slice e => recordDeps e
  | _ => []

/-- The level of a declaration follows its deepest prerequisite. -/
private def dependencyLevels (records : List Record) : Option (Array Nat) := Id.run do
  let rows := records.toArray
  let ids := Std.HashMap.ofList ((records.map (·.name)).zipIdx)
  let mut users : Array (List Nat) := Array.replicate rows.size []
  let mut counts := Array.replicate rows.size 0
  let mut ready := #[]
  for h : i in [:rows.size] do
    let deps := rows[i].fields.flatMap (fun f => recordDeps f.ty)
    for name in deps do
      let some j := ids[name]? | return none
      users := users.modify j (i :: ·)
    counts := counts.set! i deps.length
    if deps.isEmpty then ready := ready.push i
  let mut rank := Array.replicate rows.size 0
  let mut head := 0
  while head < ready.size do
    let i := ready[head]!
    head := head+1
    for j in users[i]! do
      counts := counts.modify j (·-1)
      rank := rank.modify j (max (rank[i]!+1))
      if counts[j]! == 0 then ready := ready.push j
  if ready.size != rows.size then return none
  return some rank

/-- Size dependencies of one field. An inline generic record needs the size
    only of the arguments it actually stores inline. -/
private partial def inlineParams (known : Std.HashMap String (List Bool)) : Ty → Except String (List String)
  | .var n => pure [n]
  | .named name args => do
    let some needed := known[name]? | throw name
    return (← (needed.zip args).mapM fun (uses,arg) => if uses then inlineParams known arg else pure []).flatten
  | .array _ e | .ref e | .slice e => inlineParams known e
  | _ => pure []

/-- A layout suspends on its first unresolved inline prerequisite. Providers
    wake only their waiting declarations, at the next dependency level. -/
private def inlineLevels (records : List Record) : Result (Array Nat) := do
  let rows := records.toArray
  let mut pending := Array.range rows.size
  let mut known : Std.HashMap String (List Bool) := {}
  let mut waiting : Std.HashMap String (List Nat) := {}
  let mut rank := Array.replicate rows.size 0
  let mut level := 0
  while !pending.isEmpty do
    let mut ready := #[]
    for i in pending do
      let r := rows[i]!
      match r.fields.mapM (inlineParams known ·.ty) with
      | .error name => waiting := waiting.alter name fun ws => some (i :: ws.getD [])
      | .ok fields =>
        let used := Std.HashSet.ofList fields.flatten
        rank := rank.set! i level
        ready := ready.push (r.name,r.params.map used.contains)
    let mut next := #[]
    for (name,shape) in ready do
      known := known.insert name shape
      for i in waiting.getD name [] do next := next.push i
      waiting := waiting.erase name
    pending := next
    level := level+1
  unless known.size == rows.size do
    let blocked := records.filter fun r => !known.contains r.name
    throw s!"cyclic record layout: {String.intercalate ", " (blocked.map (·.name))}"
  return rank

private partial def fieldInstances (records : Std.HashMap String Record) (caller : String) (edges : List TypeGrowth.Edge) : Ty → List TypeGrowth.Edge
  | .named name args =>
    let params := (records[name]?).map Record.params
    let edges := TypeGrowth.add edges caller name (params.getD []) args
    args.foldl (fieldInstances records caller) edges
  | .view _ e | .array _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e | .slice e => fieldInstances records caller edges e
  | _ => edges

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
    let rank ← inlineLevels records
    let edges := records.foldl (fun acc r =>
      r.fields.foldl (fun acc f => fieldInstances names r.name acc f.ty) acc) []
    TypeGrowth.check edges
    pure rank
  return byLevel records rank

theorem orderRecords_perm (ok : orderRecords records names = .ok sorted) : sorted.Perm records := by
  unfold orderRecords at ok
  split at ok <;> repeat' obtain ⟨_, _, ok⟩ := Result.bind_ok ok
  all_goals cases ok; exact byLevel_perm _ _

end Vive.Core.Check
