import Vive.BufferExport
import Vive.Analysis.SavedSlots
import Vive.Model.Optimization.Reach

namespace Vive.Model.Optimization.Scratch

open Vive.Analysis

open Language Vive.Analysis.SavedSlots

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

def analyze (reachable : Code) : Plan :=
  let seeds := pushes reachable
  if seeds.isEmpty then .marked {} else closure seeds (aliases reachable)

/-- Row stacks start empty. Their possible sources are the reachable pushes,
    propagated in either direction through physical row aliases. -/
inductive FromSave (code : Code) : Slot → Prop where
  | save (pushed : s ∈ pushes code) : FromSave code s
  | alias (source : FromSave code s) (edge : t ∈ (aliases code).getD s []) : FromSave code t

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
    obtain ⟨covers, closed⟩ := closure_closed seeds adj
    induction source with
    | save h => exact covers _ h
    | alias _ edge ih => exact closed _ ih _ edge

/-- A restore from a proven empty row takes its original failure edge with
    the entire state unchanged, even when the destination is that same row. -/
theorem empty_restore (rowAt : x[s]? = some (r : System.Row)) (empty : r.saved = []) :
    System.exec (.restore d s) x env = some (false, x) := by
  simp [System.exec, rowAt, System.Row.restore?, empty]

/-- Ordinary grants and the host's private buffer export start with empty
    stacks even on an entry row containing an owner. -/
theorem grants_empty (grants : Vive.Runtime.Service.Grants) (id : Nat) (row : r ∈ (grants.initial id).1.1) :
    r.saved = [] := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp row
  rfl

theorem export_empty {p : Model.Scheduler.Checked} (e : BufferExport.Entry p)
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

end Vive.Model.Optimization.Scratch
