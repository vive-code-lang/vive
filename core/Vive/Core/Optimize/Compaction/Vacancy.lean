import Vive.Core.RangeFacts
import Vive.Core.SlotUse

/-! Select compaction keeps with a proven vacant slot across every incoming edge. -/
namespace Vive.Core.CursorVacancy

def preserve (cursor : Nat) (writes : List Nat) (lower : Nat) : Nat :=
  if cursor ∈ writes then 0 else lower

/-- A call can replace its actuals on either exit. Other operations preserve
    the fact when their write footprint, or all their operands, miss the cursor. -/
def carry (cursor : Nat) (ok : Bool) (op : Op) (lower : Nat) : Nat :=
  match Range.writtenSlots ok op with
  | some writes => preserve cursor writes lower
  | none => if SlotUse.disjoint cursor op then lower else 0

/-- Capping controls analysis cost, without wrapping the mathematical count.
    A refused next preserves every hole. A refused keep edge is absent only
    when its positive incoming fact makes that actual outcome impossible. -/
def effect (cap cursor : Nat) (ok : Bool) (op : Op) (lower : Nat) : Option Nat :=
  match op with
  | .compactNext c dst =>
    if c = cursor ∧ dst ≠ cursor then
      some (if ok then min cap (lower+1) else lower)
    else some (carry cursor ok op lower)
  | .compactKeep c src =>
    if c = cursor then
      if ok then some (if src = cursor then 0 else lower-1)
      else if lower = 0 then some 0 else none
    else some (carry cursor ok op lower)
  | .compactLast dst _ => some (preserve cursor (if ok then [dst] else []) lower)
  | _ => some (carry cursor ok op lower)

def advance (proc : CheckedProc) (cursor pc lower : Nat) : List (Nat × Nat) :=
  match proc.code[pc]? with
  | some (.jump dst) => [(dst,lower)]
  | some (.step op yes no) =>
    ((effect (proc.code.size+1) cursor true op lower).toList.map (yes,·)) ++
    ((effect (proc.code.size+1) cursor false op lower).toList.map (no,·))
  | _ => []

def solve (proc : CheckedProc) (cursor : Nat) :=
  Analysis.forward proc.code.size 0 min (advance proc cursor)

structure Certificate (proc : CheckedProc) where
  cursor : Nat
  table : Array (Option Nat)
  closed : solve proc cursor = some table

def Certificate.admits (cert : Certificate proc) (pc cursor : Nat) : Bool :=
  cursor == cert.cursor && (cert.table[pc]?).join.any (fun n => decide (0 < n))

abbrev Plan (proc : CheckedProc) := List (Certificate proc)

def Plan.admits (plan : Plan proc) (pc cursor : Nat) := plan.any (·.admits pc cursor)

/-- Candidate selection is by cursor operand only. Each accepted table is
    independently closed over the entire CFG, including failed edges and
    loop backedges. No algorithm, source spelling, or entry fact is matched. -/
def select (proc : CheckedProc) : Plan proc :=
  let cursors := (proc.code.toList.filterMap fun
    | .step (.compactKeep cursor _) .. => some cursor
    | _ => none).eraseDups
  cursors.filterMap fun cursor =>
    match closed : solve proc cursor with
    | some table => some ⟨cursor,table,closed⟩
    | none => none

end Vive.Core.CursorVacancy
