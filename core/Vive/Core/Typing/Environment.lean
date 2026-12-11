-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model
import Vive.Core.Check.Refusals
import Vive.Core.DeferredIndex
import Vive.Core.IR.Operands

/-! Common inputs to the independent typing rules. Declarations and
    frame transitions can be checked separately from instruction shapes. -/
namespace Vive.Core.Typing

structure Env where
  records : List Record
  callee : String → Option Proc
  withoutErr : String → Bool
  caller : Proc
  slots : Array Slot
  plan : CallFrame.Plan

abbrev Env.ofLookup (p : Checked) (plan : CallFrame.Plan)
    (find : String → Option CheckedProc) (d : Proc) : Env :=
  let quiet := fun n => (find n).any (fun q => q.decl.fixedExit q.code)
  ⟨p.records,fun n => (find n).map (·.decl),
    fun n => quiet n && (p.methods.lookup n).all (·.fixedExits quiet),
    d,d.slots.toArray,plan⟩

def env (p : Checked) (d : Proc) (plan : CallFrame.Plan) : Env :=
  Env.ofLookup p plan p.findProc? d

/-- Share a first-match procedure index over a batch of workers. -/
def environments (p : Checked) (plan : CallFrame.Plan) :
    {get : Proc → Env // get = (env p · plan)} :=
  let procs := deferredIndex fun _ => p.proceduresByName
  let find := fun name => procs.get[name]?
  ⟨Env.ofLookup p plan find, by
    have same : find = p.findProc? := funext p.proceduresByName_eq
    rw [same]; rfl⟩

def Env.slot (g : Env) (i : Nat) := g.slots[i]?.getD default
def Env.ty (g : Env) (i : Nat) := (g.slot i).ty
abbrev Env.record (g : Env) := findDecl? g.records Record.name

def Env.projectField (g : Env) (t : Ty) (j : Nat) : Option Ty := do
  let .named n args := t | none
  let r ← g.record n
  let f ← (r.fieldsAt args)[j]?
  guard (r.cases.isEmpty && r.canReadFieldAt g.caller.layoutSite f.name)
  return f.ty

/-- Projection follows the actual indices from the outer record inwards. -/
def Env.project (g : Env) (i : Nat) (path : PlacePath) : Option Ty := do
  let base ← g.slots[i]?
  guard (!path.indirect || base.ty matches .ref _)
  let root := if path.indirect then base.ty.referent else base.ty
  path.fieldsRev.reverse.foldlM g.projectField root

def Env.fields (g : Env) (t : Ty) : Option (List Ty) := do
  if let .array n elem := t then return List.replicate n elem
  let .named n args := t | none
  let r ← g.record n
  guard (r.cases.isEmpty && r.canOpenAt g.caller.layoutSite)
  return (r.fieldsAt args).map (·.ty)

def Env.payload (g : Env) (t : Ty) (tag : Nat) (opening borrowed : Bool) : Option (List Ty) := do
  guard ((t matches .ref _) == borrowed)
  let .named n args := t.referent | none
  let r ← g.record n
  guard (tag < r.cases.length && (r.canOpenFrom (some g.caller.origin) || opening && r.openCases))
  return (r.caseFields args tag).map fun (f,_) => if borrowed then .ref f.ty else f.ty

/-- Numbered storage places and register operands in the allocated frame.
    Integer expressions have typed register domains instead of plain words. -/
def operands (op : Op) : List (IR.Role × Nat) × List Nat :=
  op.foldOperands ([],[]) (fun s r i => ((r,i) :: s.1,s.2)) fun s w =>
    match w with | .lit _ => s | .reg i => (s.1,i :: s.2)

end Vive.Core.Typing
