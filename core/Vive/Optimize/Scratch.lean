import Vive.BufferExport
import Vive.Optimize.Reach

namespace Vive.Optimize.Scratch

open Language

private abbrev Slot := Nat × Nat
private abbrev Slots := _root_.Std.HashSet Slot
private abbrev Adjacent := _root_.Std.HashMap Slot (List Slot)

/-- May this procedure's physical row hold a nonempty saved-word stack?
    Both native entry wrappers initialize all saved pointers to null. -/
inductive Plan where
  | marked (slots : Slots)
  | all

def Plan.mayHold (plan : Plan) (proc slot : Nat) : Bool :=
  match plan with
  | .marked slots => slots.contains (proc, slot)
  | .all => true

private abbrev Code := List Reach.Procedure

/-- Only pushes introduce saved words and only row swaps move them to a
    different slot. Keep this match exhaustive as the primitive set grows. -/
private inductive LocalFlow where
  | localOnly
  | push (slot : Nat)
  | swap (src dst : Nat)

private def localFlow : Standard.Op → LocalFlow
  | .inl (.system op) =>
    match op with
    | .save s _ => .push s
    | .move s d => .swap s d
    | .set .. | .ctz .. | .bin .. | .test .. | .allocate .. | .grow ..
    | .load .. | .store .. | .copy .. | .release .. | .clear .. | .cleanup
    | .restore .. | .views .. => .localOnly
  | .inl (.channel _) | .inl (.sendWord ..) | .inl (.recvWord ..) | .inr _ => .localOnly

private def pushes (code : Code) : Slots := Id.run do
  let mut slots : Slots := {}
  for p in code do
    for ins in p.code do
      if let some (.prim op ..) := ins then
        if let .push s := localFlow op then slots := slots.insert (p.id, s)
  return slots

private def connect (adj : Adjacent) (a b : Slot) : Adjacent :=
  (adj.alter a (fun ns => b :: ns.getD [])).alter b (fun ns => a :: ns.getD [])

/-- A child sees the same rows while it runs and leaves them in its caller's
    slots on either return. A move exchanges entire rows, including their banks
    and saved words; the destination may itself have saved words while vacant. -/
private def aliases (code : Code) : Adjacent := Id.run do
  let mut adj := {}
  for p in code do
    let width := p.source.entry.1.1.length
    let bind := fun (g : Adjacent) (callee offset count : Nat) => Id.run do
      let mut g := g
      for i in [:count] do
        g := connect g (p.id, offset + i) (callee, i)
      return g
    for ins in p.code do
      let some i := ins | continue
      match i with
      | .prim op .. =>
        if let .swap s d := localFlow op then adj := connect adj (p.id, s) (p.id, d)
      | .call cut callee .. => adj := bind adj callee 0 cut.1.1
      | .tail callee => adj := bind adj callee 0 width
      | .fork cut l r .. =>
        adj := bind (bind adj l 0 cut.1.1) r cut.1.1 (width - cut.1.1)
      | .jump _ | .branch .. | .ret _ => pure ()
  return adj

private def visit (adj : Adjacent) : Nat → Slots → List Slot → Plan
  | _, seen, [] => .marked seen
  | 0, _, _ :: _ => .all
  | n + 1, seen, v :: rest =>
    if seen.contains v then visit adj n seen rest
    else visit adj n (seen.insert v) (adj.getD v [] ++ rest)

/-- Over all procedures reachable from this entry, mark every slot connected
    to a save. An ordinary program with no saves needs no alias graph. -/
def analyze (reachable : Code) : Plan :=
  let seeds := pushes reachable
  if seeds.isEmpty then .marked {} else
    let adj := aliases reachable
    -- Each vertex expands at most once. Every initial seed or edge can add
    -- one pending visit, including duplicates across call sites.
    let budget := adj.fold (fun n _ vs => n + vs.length) seeds.size
    visit adj budget {} seeds.toList

/-- Row stacks start empty. Their possible sources are the reachable pushes,
    propagated in either direction through physical row aliases. -/
inductive FromSave (code : Code) : Slot → Prop where
  | save (pushed : s ∈ pushes code) : FromSave code s
  | alias (source : FromSave code s) (edge : t ∈ (aliases code).getD s []) : FromSave code t

private def Marked (p : Plan) (v : Slot) := p.mayHold v.1 v.2 = true

private theorem marked_iff : Marked (.marked seen) v ↔ v ∈ seen := by
  cases v
  simp only [Marked, Plan.mayHold, _root_.Std.HashSet.mem_iff_contains]

private theorem visit_closed (adj : Adjacent) (fuel : Nat) (seen : Slots) (todo : List Slot)
    (expanded : ∀ v ∈ seen, ∀ w ∈ adj.getD v [], w ∈ seen ∨ w ∈ todo) :
    (∀ v, v ∈ seen ∨ v ∈ todo → Marked (visit adj fuel seen todo) v) ∧
    (∀ v, Marked (visit adj fuel seen todo) v → ∀ w ∈ adj.getD v [], Marked (visit adj fuel seen todo) w) := by
  induction fuel generalizing seen todo with
  | zero =>
    cases todo with
    | nil =>
      constructor
      · intro v h; exact marked_iff.mpr (h.elim id (by simp))
      · intro v hv w hw; exact marked_iff.mpr ((expanded v (marked_iff.mp hv) w hw).elim id (by simp))
    | cons => exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      constructor
      · intro v h; exact marked_iff.mpr (h.elim id (by simp))
      · intro v hv w hw; exact marked_iff.mpr ((expanded v (marked_iff.mp hv) w hw).elim id (by simp))
    | cons v rest =>
      rw [visit]
      split
      · rename_i known
        have popped : ∀ x, x ∈ seen ∨ x ∈ v :: rest → x ∈ seen ∨ x ∈ rest := by
          intro x h
          rcases h with h | h
          · exact .inl h
          · rcases List.mem_cons.mp h with rfl | inRest
            · exact .inl ((_root_.Std.HashSet.mem_iff_contains).mpr known)
            · exact .inr inRest
        obtain ⟨covers, closed⟩ := ih seen rest (fun x hx w hw => popped w (expanded x hx w hw))
        exact ⟨fun w hw => covers w (popped w hw), closed⟩
      · have next : ∀ x, x ∈ seen ∨ x ∈ v :: rest →
            x ∈ seen.insert v ∨ x ∈ adj.getD v [] ++ rest := by
          intro x h
          rcases h with h | h
          · exact .inl (_root_.Std.HashSet.mem_insert.mpr (.inr h))
          · rcases List.mem_cons.mp h with rfl | inRest
            · exact .inl (_root_.Std.HashSet.mem_insert_self)
            · exact .inr (List.mem_append_right _ inRest)
        have expanded' : ∀ x ∈ seen.insert v, ∀ w ∈ adj.getD x [],
            w ∈ seen.insert v ∨ w ∈ adj.getD v [] ++ rest := by
          intro x hx w hw
          rcases _root_.Std.HashSet.mem_insert.mp hx with same | already
          · have := eq_of_beq same
            subst x
            exact .inr (List.mem_append_left _ hw)
          · exact next w (expanded x already w hw)
        obtain ⟨covers, closed⟩ := ih _ _ expanded'
        exact ⟨fun w hw => covers w (next w hw), closed⟩

theorem analyze_covers (source : FromSave code v) : (analyze code).mayHold v.1 v.2 = true := by
  unfold analyze
  dsimp only
  split
  · rename_i empty
    exfalso
    induction source with
    | save h => exact (_root_.Std.HashSet.not_mem_of_isEmpty empty) h
    | alias _ _ ih => exact ih
  · let adj := aliases code
    let seeds := pushes code
    obtain ⟨covers, closed⟩ := visit_closed adj
      (adj.fold (fun n _ vs => n + vs.length) seeds.size) {} seeds.toList
      (by simp)
    induction source with
    | save h => exact covers _ (.inr (_root_.Std.HashSet.mem_toList.mpr h))
    | alias _ edge ih => exact closed _ ih _ edge

/-- A restore from a proven empty row takes its original failure edge with
    the entire state unchanged, even when the destination is that same row. -/
theorem empty_restore (rowAt : x[s]? = some (r : System.Row)) (empty : r.saved = []) :
    System.exec (.restore d s) x env = some (false, x) := by
  simp [System.exec, rowAt, System.Row.restore?, empty]

/-- Ordinary grants and the host's private buffer export start with empty
    stacks even on an entry row containing an owner. -/
theorem grants_empty (grants : LowLevel.Grants) (id : Nat) (row : r ∈ (grants.initial id).1.1) :
    r.saved = [] := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp row
  rfl

theorem export_empty {p : LowLevel.Checked} (e : BufferExport.Entry p)
    (row : r ∈ (e.initial words).1.1) : r.saved = [] := by
  rcases List.mem_cons.mp row with rfl | tail
  · rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp tail
    rfl

/-- When a row has no saved words, closing its value and recording the receipt
    already produces the result of full cleanup. -/
theorem empty_cleanup (r : System.Row) (empty : r.saved = []) :
    r.kill = {r with val := .vacant, receipts := r.val.liveEpochs ++ r.receipts} := by
  simp [System.Row.kill, empty]

/-- A restore with no possible source for its saved words has only its failure edge. -/
def emptyRestore (plan : Plan) (id : Nat) : Constants.Statement → Option Constants.Statement
  | .prim (.inl (.system (.restore _ s))) _ no =>
    if plan.mayHold id s then none else some (.jump no)
  | _ => none

theorem emptyRestore_sound (rowAt : x[s]? = some (r : System.Row))
    (covered : r.saved ≠ [] → plan.mayHold proc s = true)
    (selected : emptyRestore plan proc (.prim (.inl (.system (.restore d s))) yes no) = some stmt) :
    stmt = .jump no ∧ System.exec (.restore d s) x env = some (false, x) := by
  cases h : plan.mayHold proc s with
  | true => simp [emptyRestore, h] at selected
  | false =>
    refine ⟨(by simpa [emptyRestore, h] using selected.symm), empty_restore rowAt ?_⟩
    simpa [h] using covered

end Vive.Optimize.Scratch
