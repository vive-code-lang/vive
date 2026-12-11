-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.IndexedSyntax

/-! Indexed logical edits forward fields and windows of selected rows.
    Derive the worker's parameters from the original argument positions. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Surface (Expr Token)

structure Path where
  written : Expr
  parent : PlacePath
  located : PlacePath.parse (Surface.Frame.residentRoot written) = some parent

private def selected? (e : Expr) : Option Path :=
  match hit : PlacePath.parse (Surface.Frame.residentRoot e) with
  | some (.index ..) => some ⟨e,_,hit⟩
  | _ => none

def path? : Expr → Option Path
  | .unary op e => if op.text == "edit" then selected? e else none
  | _ => none

/-- A shared field or window can travel with its edited sibling.
    Only the edited paths determine which resident is exchanged. -/
def operand? (args : List Expr) (arg : Expr) : Option Path :=
  match arg with
  | .unary op field =>
    if op.text == "&" && args.any (Surface.Frame.editsResident field true) then selected? field
    else path? arg
  | .window .. => if args.any (Surface.Frame.editsResident arg false) then selected? arg else none
  | _ => none

theorem path_written (hit : path? e = some p) :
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
  (args.inputs.zip args.expanded).filter fun (x,_) => x.grant?.all (·.extent?.isSome)

def paths (args : Arguments) :=
  (residents args).filterMap fun (slot,e) =>
    (path? e).map (slot.formal,·)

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
    (operand? args.expanded e).map (slot.formal,·)

abbrev SelectedRow (inputs : Arguments) (root pos : String) (entry : String × Path) :=
  root = inputs.scope.names.place entry.2.parent.receiver ∧ pos = (inputs.row.lookup entry.1).get!

abbrev EditedRow (inputs : Arguments) (root pos : String) :=
  ∃ entry ∈ paths inputs, SelectedRow inputs root pos entry

/-- The first resident operand fixes the outer row, even when it
    is a shared sibling. A written edit selects that same row. -/
def Relay.at (r : Relay) (root pos : String) : Prop :=
  ∃ entry, (selections r.inputs).head? = some entry ∧
    SelectedRow r.inputs root pos entry ∧ EditedRow r.inputs root pos

def windows (args : Arguments) (c : Surface.Frame.Callable) : Surface.Frame.ResidentWindows :=
  let chosen := selections args
  args.inputs.foldl (fun w x =>
    if (chosen.lookup x.formal).isNone then w
    else match x.grant?.bind Grant.extent? with
      | some (a,n) => w.add c x.formal a.saved n.saved
      | none => w) {}

def Relay.signature (r : Relay) := r.layout.signature r.callee

end Vive.Compiler.Correspondence.Framed.EditCall
