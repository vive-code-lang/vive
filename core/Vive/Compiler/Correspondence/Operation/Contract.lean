-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Elaborate
import Vive.Compiler.Correspondence.Marked.Reader

/-!
# Roles of a private operation

The source contract identifies each logical role by name, type, exact
anchor and occupancy on the three edges. Check these against the actual
slots of the selected worker, allowing the private wrapper to have
compiler-generated slot names. Provider roles use their original names.
The initial provider and every nested handler must be present in the
selected graph under the resolved name.
-/
namespace Vive.Compiler.Correspondence.Operation
open Core
open Surface.Operations (Syntax Signature Role Resolve)

structure Client where
  authored : Syntax
  frame : Signature
  declarations : Resolve
  select : String → Option String

def client (u : Surface.Operations.Unit) (resolve : String → Option String) (names : Selection.Names) : Client :=
  let selected := fun name => do
    let original ← resolve name
    return (Selection.symbolOf names ⟨original,[]⟩).getD original
  ⟨u.authored,u.frame,u.signatures,selected⟩

theorem client_source (built : Surface.Operations.elaborate path syntax_ defs reserved = .ok u) :
    (client u resolve names).authored = syntax_ ∧ (client u resolve names).declarations = defs :=
  Surface.Operations.elaborate_source built

def roleAt (sig : Signature) (name : String) := sig.roles.findIdx? (·.name == name)

def named (sig : Signature) := sig.roles.toList.map (·.name)

private def rootOK (root : String) (r : Role) :=
  if r.name == root then r.coreType == "slice<word>" && r.entry && r.ok && r.err && r.anchor.isNone
  else r.coreType != "slice<word>" &&
    if ["word","buffer<word>"].contains r.coreType then r.anchor.isNone else r.anchor == some root

def WellFormed (sig : Signature) :=
  (named sig).Nodup ∧ sig.root ∈ named sig ∧ sig.roles.all (rootOK sig.root) = true

instance (sig : Signature) : Decidable (WellFormed sig) := by unfold WellFormed; infer_instance

def Represents (q : CheckedProc) (sig : Signature) (formal : Bool) :=
  let root := q.decl.args[(roleAt sig sig.root).getD 0]!.name
  WellFormed sig ∧ q.decl.args.length = sig.roles.size ∧
    ∀ pair ∈ sig.roles.toList.zip q.decl.args,
      let (r,slot) := pair
      (formal = true → slot.name = r.name) ∧ slot.ty.spelling = r.coreType ∧
      slot.origins = r.anchor.map (fun _ => .exact root ()) ∧
      slot.live = r.entry ∧ q.decl.yes.contains slot.name = r.ok ∧ q.decl.no.contains slot.name = r.err

instance (q : CheckedProc) (sig : Signature) (formal : Bool) : Decidable (Represents q sig formal) := by
  unfold Represents
  infer_instance

/-- The selected parameter at this role uses the exact physical
root, including for two nominally identical views of the same range. -/
theorem Represents.anchor (frame : Represents q sig formal) (pos : (r,slot) ∈ sig.roles.toList.zip q.decl.args)
    (anchored : r.anchor = some sig.root) :
    slot.origins = some (.exact q.decl.args[(roleAt sig sig.root).getD 0]!.name ()) := by
  simpa [anchored] using (frame.2.2 _ pos).2.2.1

def contract (sig : Signature) (requested : String) : Result Signature :=
  if sig.target = requested ∧ WellFormed sig then .ok sig else .error s!"invalid role contract '{requested}'"

def Client.lookup (c : Client) (target : String) : Result Signature := do
  let name ← match target.splitOn "." with
    | ["core",n] | [n] => pure n
    | _ => throw s!"invalid provider target '{target}'"
  contract (← c.declarations name) name

structure Selected (c : Client) (p : Checked) (target : String) where
  sig : Signature
  declared : c.lookup target = .ok sig
  proc : CheckedProc
  selected : (c.select sig.target).bind p.findProc? = some proc
  accurate : Represents proc sig true

def select (c : Client) (p : Checked) (target : String) : Result (Selected c p target) := do
  match declaration : c.lookup target with
  | .error e => throw e
  | .ok sig =>
    match chosen : (c.select sig.target).bind p.findProc? with
    | none => throw s!"missing provider '{target}'"
    | some proc =>
      if same : Represents proc sig true then return ⟨sig,declaration,proc,chosen,same⟩
      else throw s!"provider role mismatch for '{target}'"

end Vive.Compiler.Correspondence.Operation
