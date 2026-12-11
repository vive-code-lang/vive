import Vive.Analysis.Flow.Solver
import Vive.Core.CallFrame.Model

/-! Select compaction keeps with a proven vacant slot across every incoming edge. -/
namespace Vive.Core.CursorVacancy

def preserve (cursor : Nat) (writes : List Nat) (lower : Nat) : Nat :=
  if cursor ∈ writes then 0 else lower

/-- The same per-exit frame rule covers both sparse and cursor vacancies. -/
def carry (cursor : Nat) (ok : Bool) (op : Op) (lower : Nat) (frames : CallFrame.Plan) : Nat :=
  if CallFrame.keeps frames cursor ok op then lower else 0

/-- Capping controls analysis cost, without wrapping the mathematical count.
    A refused next preserves every hole. A refused keep edge is absent only
    when its positive incoming fact makes that actual outcome impossible. -/
def effect (cap cursor : Nat) (ok : Bool) (op : Op) (lower : Nat)
    (frames : CallFrame.Plan := {}) : Option Nat :=
  match op with
  | .compactNext c dst =>
    if c = cursor ∧ dst ≠ cursor then
      some (if ok then min cap (lower+1) else lower)
    else some (carry cursor ok op lower frames)
  | .compactKeep c src =>
    if c = cursor then
      if ok then some (if src = cursor then 0 else lower-1)
      else if lower = 0 then some 0 else none
    else some (carry cursor ok op lower frames)
  | .compactLast dst _ => some (preserve cursor (if ok then [dst] else []) lower)
  | _ => some (carry cursor ok op lower frames)

def advance (proc : CheckedProc) (frames : CallFrame.Plan) (cursor pc lower : Nat) : List (Nat × Nat) :=
  match proc.code[pc]? with
  | some (.jump dst) => [(dst,lower)]
  | some (.step op yes no) =>
    ((effect (proc.code.size+1) cursor true op lower frames).toList.map (yes,·)) ++
    ((effect (proc.code.size+1) cursor false op lower frames).toList.map (no,·))
  | _ => []

def solve (proc : CheckedProc) (frames : CallFrame.Plan) (cursor : Nat) :=
  Analysis.forward proc.code.size 0 min (advance proc frames cursor)

structure Certificate (proc : CheckedProc) (frames : CallFrame.Plan) where
  cursor : Nat
  table : Array (Option Nat)
  closed : solve proc frames cursor = some table

def Certificate.admits (cert : Certificate proc frames) (pc cursor : Nat) : Bool :=
  cursor == cert.cursor && (cert.table[pc]?).join.any (fun n => decide (0 < n))

structure Plan (proc : CheckedProc) where
  frames : CallFrame.Plan
  certificates : List (Certificate proc frames)

def Plan.admits (plan : Plan proc) (pc cursor : Nat) := plan.certificates.any (·.admits pc cursor)

/-- Candidate selection is by cursor operand only. Each accepted table is
    independently closed over the entire CFG, including failed edges and
    loop backedges. No algorithm, source spelling, or entry fact is matched. -/
def select (proc : CheckedProc) (graph : Checked) : Plan proc :=
  let cursors := (proc.code.toList.filterMap fun
    | .step (.compactKeep cursor _) .. => some cursor
    | _ => none).eraseDups
  let needs := if cursors.isEmpty then [] else CallFrame.demands proc.code
  let frames := CallFrame.inferFrom (CallFrame.bodies graph) needs
  ⟨frames,cursors.filterMap fun cursor =>
    match closed : solve proc frames cursor with
    | some table => some ⟨cursor,table,closed⟩
    | none => none⟩

end Vive.Core.CursorVacancy
