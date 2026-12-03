import Vive.Core.CallFrame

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

def retain (f : Option Fact) (plan : CallFrame.Plan) (ok : Bool) (op : Op) :=
  f.filter fun v => CallFrame.keeps plan v.table ok op

/-- The outer option omits an impossible edge. The inner one records what
    is known about the table on a possible edge. -/
def effect (f : Option Fact) (ok : Bool) (op : Op) (plan : CallFrame.Plan := {}) : Option (Option Fact) :=
  match op with
  | .sinit table (.lit n) => some (if ok then some ⟨table, 0, n.toNat⟩ else none)
  | .sput .. =>
    match put? f op with
    | some next => if ok then some (some next) else none
    | none => some (retain f plan ok op)
  | _ => some (retain f plan ok op)

def advance (code : Array Instr) (plan : CallFrame.Plan) (pc : Nat) (f : Option Fact)
    (mayRefuse : Nat → Op → Bool := fun _ _ => true) : List (Nat × Option Fact) :=
  match code[pc]? with
  | some (.jump dst) => [(dst, f)]
  | some (.step op yes no) =>
    (yes, (effect f true op plan).join) ::
      (if mayRefuse pc op then (effect f false op plan).toList.map (no, ·) else [])
  | _ => []

def solve (code : Array Instr) (plan : CallFrame.Plan) (mayRefuse : Nat → Op → Bool := fun _ _ => true) :=
  Analysis.forward code.size none common (fun pc f => advance code plan pc f mayRefuse)

structure Certificate (code : Array Instr) (plan : CallFrame.Plan := {})
    (mayRefuse : Nat → Op → Bool := fun _ _ => true) where
  states : Array (Option (Option Fact))
  closed : solve code plan mayRefuse = some states

def Certificate.provesPut (c : Certificate code plan mayRefuse) (pc : Nat) (op : Op) : Bool :=
  (put? ((c.states[pc]?).join.join) op).isSome

/-- The caller supplies the refusal edges in its control flow. A raw machine
    analysis can include both edges of every primitive and call. -/
def analyze (code : Array Instr) (plan : CallFrame.Plan := {})
    (mayRefuse : Nat → Op → Bool := fun _ _ => true) : Option (Certificate code plan mayRefuse) := do
  unless code.any (fun i => match i with | .step (.sinit _ (.lit _)) .. => true | _ => false) do none
  match h : solve code plan mayRefuse with
  | some states => some ⟨states, h⟩
  | none => none

end Vive.Core.VacantSuffix
