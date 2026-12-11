-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.OperandRules
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Pools

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open FrameOccupancy.Composition (Facts)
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

private abbrev operands (p : Checked) : OperandRules p where
  connected := fun q _ => connected p q
  safe := safe p
  routeGap _ := "call does not route the arena and its declared ticket parents"
  operandGap _
    | .step (.destination (.finish ..)) .. => "another view or ticket may refer to the recovering arena"
    | .step (.destination _) .. => "arena, view or ticket has an unproved parent or occupancy"
    | .step (.call ..) .. | .step .joinStart .. => "a capture may leave a loan without its parent"
    | _ => "operation may replace a scoped arena operand"

abbrev Accepted (p : Checked) := (operands p).Accepted

structure Certificate (c : Arena.Certificate src p entry) : Type where
  control : Hosted.Control p c.names
  body : ∀ q, Hosted.Registered p c.names q → q.decl.nativeLeaf.isNone →
    ∃ rows, Check.flowStates src q.decl q.code p.withoutErr (CallFrame.infer p) = .ok rows ∧ Accepted p q rows
  leaf : ∀ q, Hosted.Registered p c.names q → q.decl.nativeLeaf.isSome → registers q.decl = []

def certify (c : Arena.Certificate src p entry) : Result (Certificate c) := do
  if valid : Hosted.Control p c.names then
    let all ← (operands p).check src c.names
    return ⟨valid,fun q h => (all.down q h).1,fun q h => (all.down q h).2⟩
  throw s!"{entry}: unsupported worker control flow or provider declaration"

end Vive.Core.Reference.Ownership.Arena.Scoped
