-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Pools

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open FrameOccupancy.Composition (Facts Rows factsAt)
open Linear (Kind Present role registers arguments outside)
open Interleaving

/-- The callee's ticket and its named view occupy the corresponding
    caller slots, even when the caller also holds another view of that pool. -/
def Route (d e : Proc) (xs : List Nat) (ws : List CallWindow) :=
  Linear.Route [] d e xs ws ∧ ∀ j ∈ arguments e,
    itemType d xs[j]! = itemType e j ∧ parent d xs[j]! = (parent e j).map (fun i => xs[i]!) ∧
      (parent e j).all ((arguments e).contains ·)

instance : Decidable (Route d e xs ws) := by unfold Route; infer_instance

def Settled (d : Proc) (ids : List Nat) (row : Facts) (ty : Ty) :=
  ∀ i ∈ ids, itemType d i = ty → role d i ≠ some .pool → row[i]! = .vacant

instance : Decidable (Settled d ids row ty) := by unfold Settled; infer_instance

/-- A ticket travels with its anchor, or stays with that anchor. Passing
    an owner must transfer all potentially interfering borrows as well. -/
def Captures (d : Proc) (row : Facts) (xs : List Nat) :=
  (∀ j ∈ outside d xs, (parent d j).any xs.contains → row[j]! = .vacant) ∧
  ∀ i ∈ registers d, i ∈ xs → role d i = some .pool → row[i]! ≠ .vacant →
    Settled d (outside d xs) row (itemType d i)

instance : Decidable (Captures d row xs) := by unfold Captures; infer_instance

def Bound (d : Proc) (row : Facts) (view ticket : Nat) :=
  Kind d view .view ∧ Present row view ∧ Kind d ticket .ticket ∧
    parent d ticket = some view ∧ itemType d ticket = itemType d view
instance : Decidable (Bound d row view ticket) := by unfold Bound; infer_instance

def OperationOK (d : Proc) (row : Facts) : Operation → Prop
  | .prepare pool _ => Kind d pool .pool ∧ row[pool]! = .vacant
  | .finish dst pool => Kind d pool .pool ∧ Present row pool ∧
      Settled d (registers d) row (itemType d pool) ∧ dst ∉ registers d
  | .claim ticket view _ => Bound d row view ticket ∧ row[ticket]! = .vacant
  | .fill view ticket item => Bound d row view ticket ∧ Present row ticket ∧ item ∉ registers d
  | .cancel view ticket => Bound d row view ticket ∧ Present row ticket
instance : Decidable (OperationOK d row op) := by cases op <;> unfold OperationOK <;> infer_instance

def RemoveViews (d : Proc) (row : Facts) (xs : List Nat) :=
  (∀ i ∈ registers d, i ∈ xs → role d i = some .view) ∧
  ∀ j ∈ outside d xs, (parent d j).any xs.contains → row[j]! = .vacant

def Borrow (d : Proc) (row : Facts) (dst src : Nat) (path : PlacePath) :=
  dst ∈ registers d → role d dst = some .view ∧ row[dst]! = .vacant ∧ path.fieldsRev = [] ∧
    Kind d src (if path.indirect then .view else .pool) ∧ Present row src ∧ itemType d dst = itemType d src

instance : Decidable (RemoveViews d row xs) := by unfold RemoveViews; infer_instance
instance : Decidable (Borrow d row dst src path) := by unfold Borrow; infer_instance

def SafeOp (p : Checked) (d : Proc) (row : Facts) : Op → Prop
  | .destination op => OperationOK d row op
  | .endLoans xs => RemoveViews d row xs
  | .borrow dst src path => Borrow d row dst src path
  | .call _ _ xs _ => Captures d row xs
  | op => ∀ j ∈ registers d, Schedule.preserves p d j (.step op 0 0)

instance : Decidable (SafeOp p d row op) := by unfold SafeOp; split <;> infer_instance

def connected (p : Checked) (q : CheckedProc) : Instr → Bool
  | .step (.call name _ xs ws) .. => (p.findProc? name).any fun child => decide (Route q.decl child.decl xs ws)
  | _ => true

def forked (q : CheckedProc) (pc : Nat) (row : Facts) : Bool :=
  match Parallel.site q pc with
  | .ok split => decide (Captures q.decl row split.left.slots ∧ Captures q.decl row split.right.slots)
  | .error _ => true

def safe (p : Checked) (q : CheckedProc) (i : Nat) (row : Facts) : Instr → Bool
  | .step op .. => decide (SafeOp p q.decl row op) && (if op matches .joinStart then forked q i row else true)
  | _ => true

def Accepted (p : Checked) (q : CheckedProc) (rows : Rows) :=
  Linear.Local p.records q.decl ∧ ∀ pc : Fin q.code.size, connected p q q.code[pc] ∧
    ((FrameOccupancy.Composition.state rows pc).size = (FrameOccupancy.Composition.state rows 0).size →
      safe p q pc (factsAt p.records q.decl rows pc) q.code[pc])

instance : Decidable (Accepted p q rows) := by unfold Accepted; infer_instance

structure Certificate (c : Arena.Certificate src p entry) : Type where
  control : Hosted.Control p c.names
  body : ∀ q, Hosted.Registered p c.names q → q.decl.nativeLeaf.isNone →
    ∃ rows, Check.flowStates src q.decl q.code p.withoutErr (CallFrame.infer p) = .ok rows ∧ Accepted p q rows
  leaf : ∀ q, Hosted.Registered p c.names q → q.decl.nativeLeaf.isSome → registers q.decl = []

private def refusal (p : Checked) (q : CheckedProc) (rows : Rows) : String := Id.run do
  if !decide (Linear.Local p.records q.decl) then return "a local arena operand may survive return"
  for pc in [:q.code.size] do
    let ins : Instr := q.code[pc]!
    if !connected p q ins then return s!"{pc}: call does not route the arena and its declared ticket parents"
    let row := factsAt p.records q.decl rows pc
    if (FrameOccupancy.Composition.state rows pc).size != (FrameOccupancy.Composition.state rows 0).size ||
        safe p q pc row ins then continue
    let reason : String := match (ins : Instr) with
      | .step (.destination (.finish ..)) .. => "another view or ticket may refer to the recovering arena"
      | .step (.destination _) .. => "arena, view or ticket has an unproved parent or occupancy"
      | .step (.call ..) .. | .step .joinStart .. => "a capture may leave a loan without its parent"
      | _ => "operation may replace a scoped arena operand"
    return s!"{pc}: {reason}"
  return "unverified arena flow"

private def checkProc (src : Program) (p : Checked) (total : Std.HashSet String)
    (plan : CallFrame.Plan) (q : CheckedProc) :
    Result (PLift ((q.decl.nativeLeaf.isNone → ∃ rows, Check.flowStates src q.decl q.code total plan = .ok rows ∧
      Accepted p q rows) ∧ (q.decl.nativeLeaf.isSome → registers q.decl = []))) := do
  if local_ : q.decl.nativeLeaf.isNone then
    match read : Check.flowStates src q.decl q.code total plan with
    | .error why => throw why
    | .ok rows =>
      if valid : Accepted p q rows then
        return ⟨⟨fun _ => ⟨_,rfl,valid⟩,by simp_all⟩⟩
      throw s!"{q.decl.name}:{refusal p q rows}"
  else if empty : registers q.decl = [] then return ⟨fun bad => (local_ bad).elim,fun _ => empty⟩
  else throw s!"{q.decl.name}: provider takes an arena operand"

def certify (c : Arena.Certificate src p entry) : Result (Certificate c) := do
  if valid : Hosted.Control p c.names then
    let all ← Certification.all (checkProc src p p.withoutErr (CallFrame.infer p)) p.procs
    have member (q) (hit : Hosted.Registered p c.names q) : q ∈ p.procs := by
      obtain ⟨_,_,found⟩ := hit
      exact List.mem_of_find?_eq_some (Checked.findProc?_eq _ _ ▸ found)
    return ⟨valid,fun q h => (all.down _ (member q h)).1,fun q h => (all.down _ (member q h)).2⟩
  throw s!"{entry}: unsupported worker control flow or provider declaration"

end Vive.Core.Reference.Ownership.Arena.Scoped
