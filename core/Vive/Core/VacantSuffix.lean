import Vive.Core.RangeFacts

namespace Vive.Core.VacantSuffix

/-- Every cell in [first, limit) of this table is vacant. -/
structure Fact where
  table : Nat
  first : Nat
  limit : Nat
  deriving DecidableEq

/-- A literal put in the known suffix consumes one vacancy. All strictly
    higher indices remain available. -/
def put? (fact : Option Fact) (op : Op) : Option Fact := do
  let f ← fact
  let .sput table (.lit i) _ := op | none
  if table = f.table ∧ f.first ≤ i.toNat ∧ i.toNat < f.limit then
    some { f with first := i.toNat + 1 }
  else none

def common (a b : Option Fact) : Option Fact := if a = b then a else none

def retain (f : Option Fact) (writes : Option (List Nat)) :=
  f.filter fun v => writes.any fun changed => !changed.contains v.table

/-- The outer option omits an impossible edge. The inner one records what
    is known about the table on a possible edge. -/
def effect (f : Option Fact) (ok : Bool) (op : Op) : Option (Option Fact) :=
  match op with
  | .sinit table (.lit n) => some (if ok then some ⟨table, 0, n.toNat⟩ else none)
  | .sput .. =>
    match put? f op with
    | some next => if ok then some (some next) else none
    | none => some (retain f (Range.writtenSlots ok op))
  | _ => some (retain f (Range.writtenSlots ok op))

def advance (code : Array Instr) (pc : Nat) (f : Option Fact) : List (Nat × Option Fact) :=
  match code[pc]? with
  | some (.jump dst) => [(dst, f)]
  | some (.step op yes no) =>
    ((effect f true op).toList.map (yes, ·)) ++ ((effect f false op).toList.map (no, ·))
  | _ => []

def solve (code : Array Instr) := Analysis.forward code.size none common (advance code)

structure Certificate (code : Array Instr) where
  states : Array (Option (Option Fact))
  closed : solve code = some states

def Certificate.provesPut (c : Certificate code) (pc : Nat) (op : Op) : Bool :=
  (put? ((c.states[pc]?).join.join) op).isSome

/-- The checker only runs the pass in procedures that can establish a fact. -/
def analyze (code : Array Instr) : Option (Certificate code) := do
  unless code.any (fun i => match i with | .step (.sinit _ (.lit _)) .. => true | _ => false) do none
  match h : solve code with
  | some states => some ⟨states, h⟩
  | none => none

end Vive.Core.VacantSuffix
