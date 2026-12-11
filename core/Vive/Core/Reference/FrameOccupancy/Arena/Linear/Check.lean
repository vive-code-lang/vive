-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Dependents
import Vive.Core.Reference.FrameOccupancy.Arena.OperandRules

namespace Vive.Core.Reference.Ownership.Arena.Linear
open FrameOccupancy.Composition (Facts)
open Interleaving

def outside (d : Proc) (xs : List Nat) := (registers d).filter (!xs.contains ·)
def placed (e : Proc) (xs : List Nat) := (arguments e).map (fun j => xs[j]!)

/-- Every tracked parameter has a final, whole position on return.
    Untracked arguments may repeat. Creators run without borrowed
    tickets or views in their callers. -/
def Route (issuers : List String) (d e : Proc) (xs : List Nat) (ws : List CallWindow) :=
  (e.name ∈ issuers → d.name ∈ issuers ∧ registers d = []) ∧
  (registers d).Perm (outside d xs ++ placed e xs) ∧
  (arguments e ≠ [] → ws.isEmpty) ∧
  ∀ j ∈ arguments e, Destination.Worker.boundTo xs xs[j]! j ∧ role d xs[j]! = role e j

instance : Decidable (Route issuers d e xs ws) := by unfold Route; infer_instance

def Kind (d : Proc) (i : Nat) (r : Role) := i ∈ registers d ∧ role d i = some r
instance : Decidable (Kind d i k) := by unfold Kind; infer_instance

def Present (row : Facts) (i : Nat) := row[i]!.present = some true
def Empty (row : Facts) (d : Proc) (except : Option Nat) :=
  ∀ j ∈ registers d, some j ≠ except → row[j]! = .vacant

instance : Decidable (Empty row d except) := by unfold Empty; infer_instance
instance : Decidable (Present row i) := by unfold Present; infer_instance

def OperationOK (issuers : List String) (d : Proc) (row : Facts) : Operation → Prop
  | .prepare pool _ => d.name ∈ issuers ∧ Kind d pool .pool ∧ Empty row d none
  | .finish dst pool => d.name ∈ issuers ∧ Kind d pool .pool ∧ Present row pool ∧
      Empty row d (some pool) ∧ dst ∉ registers d
  | .claim ticket view _ => Kind d view .view ∧ Present row view ∧ Kind d ticket .ticket ∧ row[ticket]! = .vacant
  | .fill view ticket item => Kind d view .view ∧ Present row view ∧ Kind d ticket .ticket ∧ Present row ticket ∧
      item ∉ registers d
  | .cancel view ticket => Kind d view .view ∧ Present row view ∧ Kind d ticket .ticket ∧ Present row ticket
instance : Decidable (OperationOK issuers d row op) := by cases op <;> unfold OperationOK <;> infer_instance

def SafeOp (p : Checked) (issuers : List String) (t : Ty) (d : Proc) (row : Facts) (op : Op) : Prop :=
  match op with
  | .destination access => element d access = t ∧ OperationOK issuers d row access
  | .endLoans xs => ∀ j ∈ registers d, j ∈ xs → role d j = some .view
  | .borrow dst src path => dst ∈ registers d → role d dst = some .view ∧ path.fieldsRev = [] ∧
      Kind d src (if path.indirect then .view else .pool) ∧ Present row src
  | .call .. => True
  | _ => ∀ j ∈ registers d, Schedule.preserves p d j (.step op 0 0)

instance : Decidable (SafeOp p names t d row op) := by unfold SafeOp; split <;> infer_instance

def connected (p : Checked) (issuers : List String) (q : CheckedProc) (pc : Nat) : Instr → Bool
  | .step (.call name _ xs ws) .. => (p.findProc? name).any fun child => decide (Route issuers q.decl child.decl xs ws)
  | .step .joinStart .. =>
    match Parallel.site q pc with
    | .ok fork => !(issuers.contains fork.left.name || issuers.contains fork.right.name)
    | .error _ => true
  | _ => true

def safe (p : Checked) (issuers : List String) (t : Ty) (d : Proc) (row : Facts) : Instr → Bool
  | .step op .. => decide (SafeOp p issuers t d row op)
  | _ => true

private abbrev operands (p : Checked) (issuers : List String) (t : Ty) : OperandRules p where
  connected := connected p issuers
  safe := fun q _ => safe p issuers t q.decl
  routeGap
    | .step (.call name ..) .. =>
      if issuers.contains name then s!"call to arena creator '{name}' from a frame with arena operands"
      else s!"call to '{name}' does not route whole arena operands"
    | _ => "a parallel worker can open or recover an arena"
  operandGap d
    | .step (.destination op) .. =>
      if element d op != t then "multiple arena element types"
      else match op with
        | .prepare .. => "another arena operand may be live at allocation"
        | .finish .. => "arena recovery requires the owner and no live tickets or views"
        | _ => "ticket or view occupancy is unproved"
    | _ => "operation may replace a scoped arena operand"

abbrev Accepted (p : Checked) (issuers : List String) (t : Ty) := (operands p issuers t).Accepted

structure Certificate (c : Arena.Certificate src p entry) where
  issuers : List String
  ty : Ty
  control : Hosted.Control p c.names
  root : arguments c.root.decl = []
  body : ∀ q, Hosted.Registered p c.names q → q.decl.nativeLeaf.isNone →
    ∃ rows, Check.flowStates src q.decl q.code p.withoutErr (CallFrame.infer p) = .ok rows ∧ Accepted p issuers ty q rows
  leaf : ∀ q, Hosted.Registered p c.names q → q.decl.nativeLeaf.isSome → registers q.decl = []

private def creators (p : Checked) : Result (List String) :=
  let seeds := p.procs.filterMap fun q =>
    if q.code.any (fun ins => ins matches .step (.destination (.prepare ..)) .. | .step (.destination (.finish ..)) ..)
    then some q.decl.name else none
  let edges := p.procs.flatMap fun q => q.code.toList.filterMap fun
    | .step (.call name ..) .. => some (q.decl.name,name)
    | _ => none
  dependents edges seeds

def certify (c : Arena.Certificate src p entry) : Result (Certificate c) := do
  let t := (p.procs.findSome? fun q => q.code.toList.findSome? fun ins => match ins with
    | .step (.destination op) .. => some (element q.decl op)
    | _ => none).getD .word
  let issuers ← creators p
  if valid : Hosted.Control p c.names ∧ arguments c.root.decl = [] then
    let all ← (operands p issuers t).check src c.names
    return ⟨issuers,t,valid.1,valid.2,fun q h => (all.down q h).1,fun q h => (all.down q h).2⟩
  if let some i := (arguments c.root.decl).head? then
    throw s!"{entry}: parameter '{(Check.slotAt c.root.decl i).name}' crosses the scoped arena boundary"
  throw s!"{entry}: unsupported worker control flow or provider declaration"

end Vive.Core.Reference.Ownership.Arena.Linear
