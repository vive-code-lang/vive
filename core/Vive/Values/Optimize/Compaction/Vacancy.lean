import Vive.Values.RangeFacts

/-! Select compaction keeps with a proven vacant slot across every incoming edge. -/
namespace Vive.Values.CursorVacancy

/-- Known disjoint writes preserve the fact. Unknown effects, including all
    calls, reset it. No shape or liveness assumption enters at procedure entry. -/
def preserve (cursor : Nat) (changed : Option (List Nat)) (lower : Nat) : Nat :=
  match changed with
  | none => 0
  | some ds => if cursor ∈ ds then 0 else lower

/-- Capping controls analysis cost, without wrapping the mathematical count.
    A refused next preserves every hole. A refused keep edge is absent only
    when its positive incoming fact makes that actual outcome impossible. -/
def effect (cap cursor : Nat) (ok : Bool) (op : Op) (lower : Nat) : Option Nat :=
  match op with
  | .compactNext c dst =>
    if c = cursor ∧ dst ≠ cursor then
      some (if ok then min cap (lower+1) else lower)
    else some 0
  | .compactKeep c src =>
    if c = cursor then
      if ok then some (if src = cursor then 0 else lower-1)
      else if lower = 0 then some 0 else none
    else some 0
  | .compactOpen .. | .compactClose .. | .call .. => some 0
  | .compactLast dst _ => some (preserve cursor (some (if ok then [dst] else [])) lower)
  | _ => some (preserve cursor (Range.writtenSlots ok op) lower)

def advance (proc : CheckedProc) (cursor pc lower : Nat) : List (Nat × Nat) :=
  match proc.code[pc]? with
  | some (.jump dst) => [(dst,lower)]
  | some (.step op yes no) =>
    ((effect (proc.code.size+1) cursor true op lower).toList.map (yes,·)) ++
    ((effect (proc.code.size+1) cursor false op lower).toList.map (no,·))
  | _ => []

def solve (proc : CheckedProc) (cursor : Nat) :=
  Optimize.forward proc.code.size 0 min (advance proc cursor)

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

end Vive.Values.CursorVacancy
