-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.IndexedSyntax

/-! Indexed logical edits forward fields and windows of selected rows.
    Derive the worker's parameters from the original argument positions. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Surface (Expr Token)

structure Path where
  written : Expr
  parent : PlacePath
  located : ∃ opened, PlacePath.parse (Surface.Frame.residentRoot written) opened = some parent

private def selected? (e : Expr) (opened : Option String) : Option Path :=
  match hit : PlacePath.parse (Surface.Frame.residentRoot e) opened with
  | some (.index ..) => some ⟨e,_,opened,hit⟩
  | _ => none

def path? (arg : Expr) (opened : Option String := none) : Option Path :=
  match arg with
  | .unary op e => if op.text == "edit" then selected? e opened else none
  | _ => none

/-- A shared field or window can travel with its edited sibling.
    Only the edited paths determine which resident is exchanged. -/
def operand? (place : String → String) (args : List Expr) (arg : Expr) (opened : Option String := none) : Option Path :=
  match arg with
  | .unary op field =>
    if op.text == "&" && args.any (Surface.Frame.editsResident place field true) then selected? field opened
    else path? arg opened
  | .window .. | .field .. => if args.any (Surface.Frame.editsResident place arg false) then selected? arg opened else none
  | _ => none

theorem path_written (hit : path? e opened = some p) :
    ∃ op, op.text = "edit" ∧ e = .unary op p.written := by
  unfold path? at hit
  split at hit
  · rename_i op x
    split at hit
    · rename_i flag
      unfold selected? at hit
      split at hit
      · cases hit
        exact ⟨op,eq_of_beq flag,rfl⟩
      · contradiction
    · contradiction
  · contradiction

/-- A whole issued descriptor is already an input. Only bare
    resident edits and their requested cuts enter the adapter. -/
private def residents (args : Arguments) :=
  (args.inputs.zip args.expanded).filter fun (x,e) =>
    if e matches .field .. then args.residents.any fun r => (r.paths.lookup x.formal).isSome
    else x.grant?.all (·.extent?.isSome)

/-- The first saved coordinate identifies the resident's receiver. -/
private def opening (args : Arguments) (input : NamedInput) : Option String :=
  (args.residents.find? (fun r => r.parent?.isNone && r.index == input.actual)).map (·.store)

def paths (args : Arguments) :=
  (residents args).filterMap fun (slot,e) =>
    (path? e (opening args slot)).map (slot.formal,·)

structure Relay where
  written : Token
  target : String
  callee : Surface.Frame.Callable
  inputs : Arguments
  layout : Surface.Frame.ResidentFrame

theorem paths_written (member : (name,p) ∈ paths args) :
    ∃ slot op, slot.formal = name ∧ op.text = "edit" ∧
      (slot,Expr.unary op p.written) ∈ args.inputs.zip args.expanded := by
  obtain ⟨⟨slot,e⟩,at_,h⟩ := List.mem_filterMap.mp member
  obtain ⟨q,found,eq⟩ := Option.map_eq_some'.mp h
  obtain ⟨named,rfl⟩ := Prod.mk.inj eq
  obtain ⟨op,ok,rfl⟩ := path_written found
  exact ⟨slot,op,named,ok,(List.mem_filter.mp at_).1⟩

def selections (args : Arguments) :=
  (residents args).filterMap fun (slot,e) =>
    (operand? args.scope.names.place args.expanded e (opening args slot)).map (slot.formal,·)

abbrev SelectedRow (inputs : Arguments) (root pos : String) (entry : String × Path) :=
  root = inputs.scope.names.place entry.2.parent.receiver ∧ pos = (inputs.row.lookup entry.1).get!

abbrev EditedRow (inputs : Arguments) (root pos : String) :=
  ∃ entry ∈ paths inputs, SelectedRow inputs root pos entry

/-- The first resident operand fixes the outer row, even when it
    is a shared sibling. A written edit selects that same row. -/
def Relay.at (r : Relay) (root pos : String) : Prop :=
  ∃ entry, (selections r.inputs).head? = some entry ∧
    SelectedRow r.inputs root pos entry ∧ EditedRow r.inputs root pos

def windows (args : Arguments) : Surface.Frame.ResidentWindows :=
  let chosen := selections args
  args.inputs.foldl (fun w x =>
    match chosen.lookup x.formal, x.grant?.bind Grant.extent? with
    | some p, some (a,n) => w.add x.formal a.saved n.saved p.written
    | _, _ => w) {}

def Relay.signature (r : Relay) := r.layout.signature r.callee

end Vive.Compiler.Correspondence.Framed.EditCall
