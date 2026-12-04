-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.State

/-! Prepare the charged operands in lexical order. A borrowed owner
uses its current adapter when it already has a resident. Transfer
occurs after argument evaluation and window preflight. On either
reply, update retained grants, edits and resident views. -/
namespace Vive.Compiler.Correspondence.Marked.Body

/-- Mode and position of an owning argument at the current call. -/
structure Operand where
  actual : Binding
  mode : Surface.ParamMode
  key : Option Key
  parent? : Option Key
  temporary : Bool

private def parentView (pos : Nat) (key : Key) (v : Atom) (borrowed : Bool) : Action Operand := do
  let current := (← current).residents.find? (·.parent == key)
  let fresh := current.isNone && !borrowed
  let arg := (current.map (·.adapter)).getD (if borrowed then v else .reference v)
  return ⟨⟨pos,arg⟩,.view,if borrowed then some key else none,some key,fresh⟩

def prepare (pos : Nat) (ty : Surface.Ty) (mode : Surface.ParamMode) (v : Datum) : Action Operand := do
  match v with
  | .atom a => return ⟨⟨pos, a⟩, mode, none,none,false⟩
  | .owner key =>
    let some d := (← current).pending.lookup key | missing "the owner already left its lexical scope"
    unless d.ty == ty do missing "owner type differs from formal"
    if mode == .view then return ← parentView pos key d.owner false
    unless mode == .take || mode == .edit do missing "requires a consuming or editable place"
    return ⟨⟨pos,d.owner⟩,mode,some key,none,false⟩
  | .grant key =>
    let some g := (← current).grants[key]? | missing "missing grant"
    unless g.ty == ty do missing "grant type differs from formal"
    if mode == .view then return ← parentView pos key g.value g.borrowed
    unless mode == .edit && !g.borrowed do missing "grant access differs"
    return ⟨⟨pos,g.value⟩,mode,some key,none,false⟩
  | .resident key =>
    let some r := (← current).residents.find? (·.key == key) | missing "resident after its scope"
    unless r.ty == ty do missing "resident type differs from formal"
    unless mode == .edit do missing "requires an editable resident"
    return ⟨⟨pos,r.value⟩,mode,some key,none,false⟩
  | .window site child =>
    unless ← test (Test.present child) do leave site .guard .trap
    return ⟨⟨pos,child⟩,mode,none,none,false⟩
  | .result .. | .packed .. => missing "expected a single-place argument"

def transfer (index : Nat) (args : List Operand) (item : Key × Obligation) : Option (Key × Obligation) :=
  match args.find? (·.key == some item.1) with
  | some {mode := .take, ..} => none
  | some {mode := .edit, actual, ..} => some (item.1, {item.2 with owner := .reply index actual.slot})
  | _ => some item

private def restored (i : Nat) (grants : Surface.SiteMap Grant) (arg : Operand) :=
  match arg.key with
  | none => grants
  | some key => match grants[key]? with
    | none => grants
    | some g => grants.insert key {g with value := .reply i arg.actual.slot}

def Resident.after (r : Resident) (i : Nat) (args : List Operand) : Resident :=
  let value := (args.find? (·.key == some r.key)).map fun op => Atom.reply i op.actual.slot
  let adapter := (args.find? (·.parent? == some r.parent)).map fun op => Atom.reply i op.actual.slot
  {r with value := value.getD r.value, adapter := adapter.getD r.adapter}

/-- Transfer occurs at dispatch, after the arguments finish evaluating.
Both replies see the same set of remaining duties. An edit returns the
updated value of the same binding in its declared input slot. -/
def State.after (s : State) (args : List Operand) : State :=
  { s with
    pending := s.pending.filterMap (transfer s.index args)
    residents := s.residents.map (fun r => r.after s.index args)
    grants := args.foldl (restored s.index) s.grants
    index := s.index+1 }

def kept (args : List Operand) (key : Key) :=
  match args.find? (·.key == some key) with
  | some {mode := .take, ..} => false
  | _ => true

def identities (args : List Operand) := args.filterMap fun op => op.key <|> op.parent?

def moved (args : List Operand) :=
  (args.filterMap fun op => if op.mode == .take then op.key else none).length

private def parentSafe (args : List Operand) (loan : Resident) :=
  args.all fun op => op.key != some loan.parent || op.mode == .view

/-- The taking operands remove one initial segment of the pending
stack. Each owner occurs once and active loans retain their parents. -/
def State.canPass (s : State) (args : List Operand) :=
  let keys := s.pending.map Prod.fst
  let n := moved args
  decide (identities args).Nodup && s.residents.all (parentSafe args) &&
    n ≤ keys.length && (keys.take n).all (fun k => !kept args k) && (keys.drop n).all (kept args)

/-- Outstanding duties in stack order, followed by the retained editable
    grants in reverse binding order. Exclude values passed to the callee. -/
def State.reserved (s : State) (args : List Operand) : List Atom :=
  let grants := s.names.filterMap fun (_,key) => do
    let held ← s.grants[key]?
    if held.borrowed then none else some held.value
  let candidates := s.pending.map (·.2.owner) ++ grants
  candidates.filter fun value => !args.any (fun arg => decide (arg.actual.value = value))

private def State.offers (s : State) (args : List Operand) : List Binding :=
  if s.capture then (s.reserved args).zipIdx.map fun (x,i) => ⟨i,x⟩
  else args.map (·.actual)

def ask (target : String) (args : List Operand) (keep copied : Option Nat := none) : Action (Nat × Bool) :=
  ⟨fun s k => if !s.canPass args then .unsupported "invalid owner transfer" else .call target (s.offers args) fun ok =>
    let ended := args.reverse.filterMap fun op =>
      if op.temporary && (!ok || keep != some op.actual.slot) then some (Atom.reply s.index op.actual.slot)
      else none
    let snapshot := if ok then copied.toList.map (Atom.reply s.index) else []
    (retire (snapshot ++ ended)).run (s.after args) fun _ => k (s.index, ok)⟩

def resident (key : Key) (i : Nat) (args : List Operand) (loan : Surface.Provider.ResidentPlan) : Action Datum := do
  let some op := args.find? (·.actual.slot == loan.reference) | missing "missing resident reference"
  let some parent := op.parent? | missing "missing resident parent"
  let r := Resident.mk (.named loan.role) key (.reply i loan.output) parent (.reply i loan.reference) op.temporary
  changeState fun s => {s with residents := r :: s.residents}
  return .resident key

end Vive.Compiler.Correspondence.Marked.Body
