-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.IndexedSyntax

/-! Indexed logical edits forward fields of a single resident row.
    Derive both parameter lists from the original argument positions. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Surface (Expr Token)

def path? : Expr → Option PlacePath
  | .unary op e => if op.text == "edit" then
      (PlacePath.parse e).filter (fun p => p matches .index ..)
    else none
  | _ => none

theorem path_written (hit : path? e = some p) :
    ∃ op, op.text = "edit" ∧ e = .unary op p.rebuild := by
  unfold path? at hit
  split at hit
  · rename_i op x
    split at hit
    · rename_i flag
      simp at hit
      exact ⟨op,eq_of_beq flag,by rw [PlacePath.exact hit.1]⟩
    · contradiction
  · contradiction

def paths (args : Arguments) :=
  (args.inputs.zip args.expanded).filterMap fun (slot,e) =>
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
    root = r.inputs.scope.names.place path.receiver ∧ pos = (r.inputs.row.lookup field).get!

theorem paths_written (member : (name,p) ∈ paths args) :
    ∃ slot op, slot.formal = name ∧ op.text = "edit" ∧
      (slot,Expr.unary op p.rebuild) ∈ args.inputs.zip args.expanded := by
  obtain ⟨⟨slot,e⟩,at_,h⟩ := List.mem_filterMap.mp member
  obtain ⟨q,found,eq⟩ := Option.map_eq_some'.mp h
  obtain ⟨named,rfl⟩ := Prod.mk.inj eq
  obtain ⟨op,ok,rfl⟩ := path_written found
  exact ⟨slot,op,named,ok,at_⟩

def Relay.kept (r : Relay) :=
  let chosen := paths r.inputs
  r.callee.frame.formals.filter fun f => (chosen.lookup f.name).isNone

def Relay.arguments (r : Relay) :=
  let chosen := paths r.inputs
  r.callee.frame.formals.map fun f =>
    match chosen.lookup f.name with
    | none => f.name
    | some path => ".".intercalate (r.row :: path.selectors.getLast!)

/-- At each enclosing row the index of its child follows the
    arguments already forwarded by that child. -/
def Relay.indices (r : Relay) := r.children.reverse.map Child.index

def Relay.signature (r : Relay) : Source.Signature :=
  let keep := r.kept.map fun f => {f with type := f.type <|> r.callee.frame.resultType f.name}
  let inputs := EditorSource.formal (r.row,r.element) :: keep ++
    r.indices.map fun n => EditorSource.formal (n,"word")
  {entry := inputs.map Source.Field.slot, ok := r.callee.editorExit inputs, err := ⟨true,[]⟩}

end Vive.Compiler.Correspondence.Framed.EditCall
