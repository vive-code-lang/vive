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

/-- One lexical loan keeps the returned resident and a shared adapter
for its parent. The outermost producer opens the adapter when needed. -/
structure Resident where
  ty : Surface.Ty
  key : Key
  value : Atom
  parent : Key
  adapter : Atom
  opened : Bool

def Resident.retired (r : Resident) := if r.opened then [r.value,r.adapter] else [r.value]

/-- A live resource can require explicit disposition. An eligible
finalizer permits trap cleanup. A policy additionally permits ordinary
failure cleanup. -/
structure Obligation where
  ty : Surface.Ty
  owner : Atom
  finish : Option Finalizer
  policy : Option Surface.Ownership.FailurePolicy
  dispose : Disposal

def Obligation.terminal (o : Obligation) : Option Duty :=
  o.finish.map fun finish => ⟨o.owner,finish,o.policy.getD .keep⟩

inductive Counts where
  | expanded
  | phases
  deriving BEq

structure State where
  capture : Bool := false
  counts : Counts := .expanded
  records : List Core.Record := []
  grants : Surface.SiteMap Grant := {}
  residents : List Resident := []
  repeating : Bool := false
  motion : Motion := .ordinary
  index : Nat := 0
  names : List (String × Key) := []
  vars : Surface.SiteMap Datum := {}
  pending : List (Key × Obligation) := []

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
def State.terminals (s : State) := s.pending.filterMap fun (_,o) => o.terminal
def State.duties (s : State) := s.loans.map Duty.release ++ s.terminals

def State.canLeave (s : State) (mode : Failure Atom) := s.pending.all fun (_,o) =>
  o.finish.isSome && ((mode matches .trap) || o.policy.isSome)

def State.unwind (s : State) :=
  let refs := s.loans.map (fun v => Unwind.one (.release v) .done)
  Unwind.sequence (refs ++ s.pending.map (fun (_,o) => o.dispose o.owner))

def leave (site : Surface.Site) (cause : Cause) (why : Failure Atom) : Action α :=
  ⟨fun s _ => if s.canLeave why then .stop (.cleanup site cause s.duties why) s.grants
    else if why matches .trap then .stop (.unwind site cause s.unwind) s.grants
    else .unsupported "failure requires explicit disposition of a live owner"⟩

theorem leave_duties (can : State.canLeave s why) :
    (leave site cause why).run s k = .stop (.cleanup site cause s.duties why) s.grants := by simp [leave,can]

def publish (out : Exit) : Action α := do
  closeResidents
  ⟨fun s _ => if s.pending.isEmpty then .stop out s.grants else .unsupported "return with a live owner"⟩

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
  let s ← current
  if !s.pending.isEmpty || !s.residents.isEmpty then checked site (← readResult (domain c.types bad)) err
  leave site cause (.error err)

def activeResult (c : Expression.Source) (site : Surface.Site) (cause : Cause) : Datum → Action Datum
  | .result true v => pure v
  | .result false e => do refuse c site cause (← word e)
  | _ => missing "expected a Result"

def acquire (key : Key) (o : Obligation) : Action Datum := do
  if ((← current).pending.lookup key).isSome then missing "duplicate acquisition"
  changeState fun s => {s with pending := (key,o) :: s.pending}
  return .owner key

def obligation (c : Expression.Source) (records : List Core.Record) (ty : Surface.Ty) (v : Atom) : Obligation :=
  ⟨ty,v,(finalizer c ty.spelling).toOption,none,disposal c records ty⟩

def receive (c : Expression.Source) (key : Key) (ty : Surface.Ty) (v : Atom) : Action Datum := do
  acquire key (obligation c (← current).records ty v)

def marked (ty : Surface.Ty) (d : Duty) : Obligation :=
  ⟨ty,d.owner,some d.finish,some d.policy,fun owner => .one {d with owner} .done⟩

def enroll (binding : Enrollment) : Action Unit := ⟨fun s k => .enroll binding (k () s)⟩

def own (name : Surface.Token) (ty : Surface.Ty) (d : Duty) : Action Unit := do
  let prior := (← current).terminals
  let value ← acquire name.toSite.key (marked ty d)
  bindName name value
  enroll ⟨name,ty,d,prior⟩

def State.remove (s : State) (key : Key) := {s with pending := s.pending.filter (·.1 != key)}

def give (ty : Surface.Ty) : Datum → Action Atom
  | .owner key => ⟨fun s k =>
    match s.pending.lookup key with
    | none => .unsupported "owner was already transferred"
    | some o =>
      if o.ty = ty then k o.owner (s.remove key)
      else .unsupported "returned owner has a different nominal type"⟩
  | _ => missing "requires a live owning place"

def adoptValue (name : Surface.Token) (ty : Surface.Ty) (finish : Finalizer) (pol : Surface.Ownership.FailurePolicy)
    (value : Datum) : Action Unit := do
  own name ty ⟨← give ty value,finish,pol⟩

def grant (name : Surface.Token) (ty : Surface.Ty) (borrowed : Bool) (value : Atom) : Action Unit := do
  let key := name.toSite.key
  changeState fun s => { (s.bind name (.grant key)) with grants := s.grants.insert key ⟨ty,borrowed,value⟩ }

end Vive.Compiler.Correspondence.Marked.Body
