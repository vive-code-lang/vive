-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.IndexedSyntax

/-! Indexed logical edits forward fields and windows of one resident.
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

structure Child where
  fields : List String
  row : String
  element : String

def Child.index (c : Child) := c.row ++ "_index"

structure Relay where
  written : Token
  target : String
  callee : Surface.Frame.Callable
  inputs : Arguments
  row : String
  element : String
  children : List Child := []

/-- The first indexed input fixes the receiver and saved coordinate for this call. -/
def Relay.at (r : Relay) (root pos : String) : Prop :=
  ∃ field path, (paths r.inputs).head? = some (field,path) ∧
    root = r.inputs.scope.names.place path.parent.receiver ∧ pos = (r.inputs.row.lookup field).get!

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

def Relay.kept (r : Relay) :=
  let chosen := selections r.inputs
  r.callee.frame.formals.filter fun f => (chosen.lookup f.name).isNone

def windows (args : Arguments) (c : Surface.Frame.Callable) : Surface.Frame.ResidentWindows :=
  let chosen := selections args
  args.inputs.foldl (fun w x =>
    if (chosen.lookup x.formal).isNone then w
    else match x.grant?.bind Grant.extent? with
      | some (a,n) => w.add c x.formal a.saved n.saved
      | none => w) {}

def Relay.cuts (r : Relay) := windows r.inputs r.callee

def Relay.arguments (r : Relay) :=
  let cuts := r.cuts
  let chosen := selections r.inputs
  r.callee.frame.formals.map fun f =>
    match chosen.lookup f.name with
    | none => f.name
    | some path => cuts.address f.name (".".intercalate (r.row :: path.parent.selectors.getLast!))

/-- At each enclosing row the index of its child follows the
    arguments already forwarded by that child. -/
def Relay.indices (r : Relay) := r.children.reverse.map Child.index

def Relay.signature (r : Relay) : Source.Signature :=
  let keep := r.kept.map fun f => {f with type := f.type <|> r.callee.frame.resultType f.name}
  let inputs := EditorSource.formal (r.row,r.element) :: keep ++
    ((r.cuts.operands.map Prod.fst) ++ r.indices).map fun n => EditorSource.formal (n,"word")
  {entry := inputs.map Source.Field.slot, ok := r.callee.editorExit inputs, err := r.callee.editorExit inputs false}

end Vive.Compiler.Correspondence.Framed.EditCall
