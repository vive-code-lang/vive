import Vive.Core.IR.Program
import Vive.Analysis.Flow.Graph
import Vive.Analysis.Flow.Solver
import Vive.Core.WrittenSlots

namespace Vive.Core.Range

/-- One candidate relation between a cursor, its exclusive limit and a storage
    length in elements. Slots can have different roles in other rules. -/
structure Rule where
  storage : Nat
  index : Nat
  limit : Nat
  deriving DecidableEq, Inhabited

structure State where
  length : Nat
  index : Nat
  limit : Nat

structure Facts where
  cap : Bool := false
  inside : Bool := false
  deriving DecidableEq, Inhabited

def Valid (f : Facts) (s : State) :=
  (f.cap = true → s.limit ≤ s.length) ∧ (f.inside = true → s.index < s.length)

def join (l r : Facts) : Facts := ⟨l.cap && r.cap, l.inside && r.inside⟩

/-- A transition records which observations survive, whether an unsigned
    comparison succeeded, and whether the limit was read from this storage. -/
structure Effect where
  sameLength : Bool := false
  sameIndex : Bool := false
  sameLimit : Bool := false
  compared : Bool := false
  measured : Bool := false

def Effect.permits (e : Effect) (s t : State) :=
  (e.sameLength = true → t.length = s.length) ∧
  (e.sameIndex = true → t.index = s.index) ∧
  (e.sameLimit = true → t.limit = s.limit) ∧
  (e.compared = true → t.index < t.limit) ∧
  (e.measured = true → t.limit ≤ t.length)

def Effect.apply (e : Effect) (f : Facts) : Facts :=
  let cap := e.measured || f.cap && e.sameLength && e.sameLimit
  ⟨cap, (f.inside && e.sameLength && e.sameIndex) || (cap && e.compared)⟩

def Rule.writes (r : Rule) (destinations : List Nat) : Effect :=
  ⟨!destinations.contains r.storage,!destinations.contains r.index,!destinations.contains r.limit,false,false⟩

/-- The strict arm of either comparison establishes `index < limit`. -/
def indexLimit? : Instr → Option (Nat × Nat)
  | .step (.cmp .lt (.reg i) (.reg n)) .. | .step (.cmp .le (.reg n) (.reg i)) .. => some (i,n)
  | _ => none

def Rule.comparison (r : Rule) : Cmp → Arg → Arg → Bool → Bool
  | .lt,.reg i,.reg n,true | .le,.reg n,.reg i,false => i == r.index && n == r.limit
  | _,_,_,_ => false

def Rule.effect (r : Rule) (ok : Bool) (op : Op) : Effect :=
  let base := ((writtenSlots ok op).map r.writes).getD {}
  match op with
  | .store .. => { base with sameLength := true }
  | .cmp fn a b => { base with compared := r.comparison fn a b ok }
  | .len d s => { base with measured := d == r.limit && s == r.storage && d != s }
  | _ => base

def Rule.edges (r : Rule) (ins : Instr) := ins.mapEdges (r.writes []) r.effect

def Rule.graph (r : Rule) (proc : CheckedProc) := proc.code.map r.edges

abbrev Step (g : Analysis.FlowGraph Effect) := g.Step Effect.permits

def Rule.solve (r : Rule) (proc : CheckedProc) (gate : Bool) :=
  Analysis.forward proc.code.size ⟨gate,false⟩ join
    (Analysis.FlowGraph.transfer (r.graph proc) (fun _ => Effect.apply))

structure Certificate (proc : CheckedProc) (gated : Bool) where
  rule : Rule
  table : Array (Option Facts)
  closed : rule.solve proc gated = some table

def Certificate.admits (c : Certificate proc gated) (pc owner : Nat) (idx : Arg) :=
  owner == c.rule.storage && (match idx with | .reg i => i == c.rule.index | _ => false) &&
    (c.table[pc]?).join.any (·.inside)

end Vive.Core.Range
