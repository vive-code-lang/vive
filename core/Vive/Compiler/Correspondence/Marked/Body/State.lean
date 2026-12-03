-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Trace

namespace Vive.Compiler.Correspondence.Marked.Body

abbrev Key := Nat × Nat

/-- An owner name refers to its current value. A scalar value is a snapshot. -/
inductive Datum where
  | atom (value : Atom)
  | owner (key : Key)
  | grant (key : Key)
  | resident (key : Key)
  | window (site : Surface.Site) (value : Atom)
  | result (ok : Bool) (payload : Datum)
  | packed (ty : Surface.Ty) (lanes : List Atom)
  deriving Inhabited

inductive Motion where
  | ordinary | nextIteration | finish
  deriving BEq

/-- An incoming retained reference or editable place gives access.
Its owner lives in the caller. The returned grant is carried forward. -/
structure Grant where
  borrowed : Bool
  value : Atom

/-- One lexical loan keeps the returned resident and a shared adapter
for its parent. The outermost producer opens the adapter when needed. -/
structure Resident where
  key : Key
  value : Atom
  parent : Key
  adapter : Atom
  opened : Bool

def Resident.retired (r : Resident) := if r.opened then [r.value,r.adapter] else [r.value]

structure State where
  records : List Core.Record := []
  grants : Surface.SiteMap Grant := {}
  residents : List Resident := []
  unmarked : List Key := []
  motion : Motion := .ordinary
  index : Nat := 0
  names : List (String × Key) := []
  vars : Surface.SiteMap Datum := {}
  pending : List (Key × Duty) := []

def State.bind (s : State) (name : Surface.Token) (v : Datum) : State :=
  { s with names := (name.text, name.toSite.key) :: s.names, vars := s.vars.insert name.toSite.key v }

def State.get? (s : State) (name : String) := (s.names.lookup name).bind (s.vars[·]?)

structure Action (α : Type) where
  run : State → (α → State → Script) → Script

instance : Monad Action where
  pure a := ⟨fun s k => k a s⟩
  bind act f := ⟨fun s k => act.run s fun a t => (f a).run t k⟩

def current : Action State := ⟨fun s k => k s s⟩
def changeState (f : State → State) : Action Unit := ⟨fun s k => k () (f s)⟩

def missing (why : String) : Action α := ⟨fun _ _ => .unsupported why⟩

def readResult : Core.Result α → Action α
  | .ok a => pure a
  | .error why => missing why

def retired (values : List Atom) (next : Script) :=
  values.foldr (fun v k => .call .release [⟨0,v⟩] fun _ => k) next

def retire (values : List Atom) : Action Unit :=
  ⟨fun s k => retired values (k () {s with index := s.index + values.length})⟩

def closeResidents (inherited : Nat := 0) : Action Unit := do
  let active := (← current).residents
  let new := active.length - inherited
  changeState fun s => {s with residents := active.drop new}
  retire ((active.take new).flatMap Resident.retired)

def State.loans (s : State) := s.residents.flatMap Resident.retired
def State.duties (s : State) := s.loans.map Duty.release ++ s.pending.map Prod.snd

def State.canLeave (s : State) : Failure Atom → Bool
  | .trap => true
  | .error _ => !s.pending.any (fun (key,_) => s.unmarked.contains key)

def leave (site : Surface.Site) (cause : Cause) (why : Failure Atom) : Action α :=
  ⟨fun s _ => if s.canLeave why then .stop (.cleanup site cause s.duties why)
    else .unsupported "error with a live unmarked duty"⟩

theorem leave_duties (can : State.canLeave s why) :
    (leave site cause why).run s k = .stop (.cleanup site cause s.duties why) := by simp [leave,can]

def success (a : Atom) : Action α := do
  closeResidents
  ⟨fun s _ => if s.pending.isEmpty then .stop (.success a)
    else .unsupported "success with a live owner"⟩

def test (p : Test) : Action Bool := ⟨fun s k => .test p fun b => k b s⟩

def checked (site : Surface.Site) (d : Domain) (v : Atom) : Action Unit :=
  ⟨fun s k => d.select Script.test v (k () s) ((leave site .guard .trap).run s k)⟩

def lookup (name : String) : Action Datum := do
  let some v := (← current).get? name | missing s!"missing binding '{name}'"
  return v

def bindName (name : Surface.Token) (v : Datum) : Action Unit :=
  changeState fun s => s.bind name v

def assign (name : String) (v : Datum) : Action Unit := do
  let some key := (← current).names.lookup name | missing s!"missing binding '{name}'"
  changeState fun s => {s with vars := s.vars.insert key v}

def inScope (body : Action α) : Action α := do
  let before ← current
  let v ← body
  closeResidents before.residents.length
  unless (← current).pending.all (fun (key, _) => (before.pending.lookup key).isSome) do
    missing "a marked owner escapes its lexical block"
  changeState fun s => {s with names := before.names}
  return v

def word : Datum → Action Atom
  | .atom v => pure v
  | _ => missing "expected one scalar or returned owner"

def refuse (c : Expression.Source) (site : Surface.Site) (cause : Cause) (err : Atom) : Action α := do
  let .result _ bad := c.fn.result | missing "requires a Result return contract"
  if !(← current).pending.isEmpty then checked site (← readResult (domain c.types bad)) err
  leave site cause (.error err)

def active (c : Expression.Source) (site : Surface.Site) (cause : Cause) : Datum → Action Datum
  | .result true v => pure v
  | .result false e => do refuse c site cause (← word e)
  | _ => missing "expected a Result"

def own (name : Surface.Token) (d : Duty) : Action Unit := do
  let key := name.toSite.key
  changeState fun s => { (s.bind name (.owner key)) with pending := (key, d) :: s.pending }

def takeInput (name : Surface.Token) (value : Atom) (finish : Finalizer) : Action Unit := do
  own name ⟨value,finish,.keep⟩
  changeState fun s => {s with unmarked := name.toSite.key :: s.unmarked}

def grant (name : Surface.Token) (borrowed : Bool) (value : Atom) : Action Unit := do
  let key := name.toSite.key
  changeState fun s => { (s.bind name (.grant key)) with grants := s.grants.insert key ⟨borrowed,value⟩ }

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

def prepare (pos : Nat) (mode : Surface.ParamMode) (v : Datum) : Action Operand := do
  match v with
  | .atom a => return ⟨⟨pos, a⟩, mode, none,none,false⟩
  | .owner key =>
    let some d := (← current).pending.lookup key | missing "the owner already left its lexical scope"
    if mode == .view then return ← parentView pos key d.owner false
    return ⟨⟨pos,d.owner⟩,mode,some key,none,false⟩
  | .grant key =>
    let some g := (← current).grants[key]? | missing "missing grant"
    if mode == .view then return ← parentView pos key g.value g.borrowed
    unless mode == .edit && !g.borrowed do missing "grant access differs"
    return ⟨⟨pos,g.value⟩,mode,some key,none,false⟩
  | .resident key =>
    let some r := (← current).residents.find? (·.key == key) | missing "resident after its scope"
    unless mode == .edit do missing "requires an editable resident"
    return ⟨⟨pos,r.value⟩,mode,some key,none,false⟩
  | .window site child =>
    unless ← test (Test.present child) do leave site .guard .trap
    return ⟨⟨pos,child⟩,mode,none,none,false⟩
  | .result .. | .packed .. => missing "expected a single-place argument"

def transfer (index : Nat) (args : List Operand) (item : Key × Duty) : Option (Key × Duty) :=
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

def ask (target : String) (args : List Operand) (keep : Option Nat := none) : Action (Nat × Bool) :=
  ⟨fun s k => .call target (args.map (·.actual)) fun ok =>
    let ended := args.reverse.filterMap fun op =>
      if op.temporary && (!ok || keep != some op.actual.slot) then some (Atom.reply s.index op.actual.slot)
      else none
    (retire ended).run (s.after args) fun _ => k (s.index, ok)⟩

def resident (key : Key) (i : Nat) (args : List Operand) (loan : Surface.Provider.ResidentPlan) : Action Datum := do
  let some op := args.find? (·.actual.slot == loan.reference) | missing "missing resident reference"
  let some parent := op.parent? | missing "missing resident parent"
  let r := Resident.mk key (.reply i loan.output) parent (.reply i loan.reference) op.temporary
  changeState fun s => {s with residents := r :: s.residents}
  return .resident key

end Vive.Compiler.Correspondence.Marked.Body
