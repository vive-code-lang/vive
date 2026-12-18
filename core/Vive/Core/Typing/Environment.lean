-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model
import Vive.Core.Check.Flow.Windows
import Vive.Core.Check.PlaceKeys
import Vive.Core.Check.Refusals
import Vive.Core.DeferredIndex
import Vive.Core.IR.Operands
import Vive.Core.Loans.Rebase
import Vive.Core.ValueInputs

/-! Common inputs to the independent typing rules. Declarations and
    frame transitions can be checked separately from instruction shapes. -/
namespace Vive.Core.Typing

/-- Reuse the declared lenders for every release in one frame.
    Only a named lender needs the spellings after private input binding. -/
structure WindowIndex where
  rows : List Nat
  known : Std.HashSet String
  names : Thunk (Array String)

def WindowIndex.ofSlots (d : Proc) (slots : Array Slot) : WindowIndex :=
  let rows := Check.Flow.namedWindows slots
  ⟨rows,WindowOrigins.lenders (fun i => (slots[i]?.getD default).origins) rows,
    Thunk.mk fun _ => (ValueInputs.workingNames d).toArray⟩

structure Env where
  records : List Record
  callee : String → Option Proc
  withoutErr : String → Bool
  caller : Proc
  slots : Array Slot
  plan : CallFrame.Plan
  windows : Thunk {index // index = WindowIndex.ofSlots caller slots}
  places : Thunk {ps // ps = Check.Places.ofSlots slots}

abbrev Env.ofLookup (p : Checked) (plan : CallFrame.Plan) (callee : String → Option Proc)
    (quiet : String → Bool) (methods : String → Option ProcedureBindings) (d : Proc) : Env :=
  let slots := d.slots.toArray
  ⟨p.records,callee,fun n => quiet n && (methods n).all (·.fixedExits quiet),d,slots,plan,
    Thunk.mk fun _ => ⟨_,rfl⟩,Thunk.mk fun _ => ⟨_,rfl⟩⟩

def env (p : Checked) (d : Proc) (plan : CallFrame.Plan) : Env :=
  Env.ofLookup p plan (fun n => (p.findProc? n).map (·.decl))
    (fun n => (p.findProc? n).any (fun q => q.decl.fixedExit q.code)) (p.methods.lookup ·) d

/-- Keep the first declaration for each name and check its refusal status
    once. The shared table does not retain instruction arrays. -/
def environments (p : Checked) (plan : CallFrame.Plan) :
    {get : Proc → Env // get = (env p · plan)} :=
  let header := fun q : CheckedProc => (q.decl,q.decl.fixedExit q.code)
  let procs := deferredIndex fun _ => p.indexByName header
  let lookup := fun name => procs.get[name]?
  let callee := fun name => (lookup name).map Prod.fst
  let quiet := fun name => (lookup name).any Prod.snd
  let methods := Analysis.Associations.ofList p.methods
  ⟨Env.ofLookup p plan callee quiet methods.lookup, by
    have eq n : lookup n = (p.findProc? n).map header := p.indexByName_eq header n
    have found : callee = (fun n => (p.findProc? n).map (·.decl)) := by
      funext name
      simp only [callee,eq,Option.map_map]
      rfl
    have exit : quiet = (fun n => (p.findProc? n).any (fun q => q.decl.fixedExit q.code)) := by
      funext name
      simp only [quiet,eq]
      cases p.findProc? name <;> rfl
    rw [found,exit]; rfl⟩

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
