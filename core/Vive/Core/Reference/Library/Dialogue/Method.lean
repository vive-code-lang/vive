-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Script

/-! Resolve a dialogue target to its actual selected declaration. -/
namespace Vive.Core.Reference.Library.Dialogue

open Machine (findProc)
open Provider (Invocation)

structure Method (p : Checked) (dst : Target) where
  name : String
  proc : CheckedProc
  found : findProc p name = .ok proc
  target : target name proc = dst

def method? (p : Checked) (dst : Target) : Option (Method p dst) := do
  let candidate : Option String := match dst with
    | .procedure name => some name
    | .external _ => (p.procs.find? dst.providedBy).map (·.decl.name)
    | .primitive _ => none
  let name ← candidate
  match found : findProc p name with
  | .error _ => none
  | .ok proc =>
    if h : target name proc = dst then some ⟨name,proc,found,h⟩ else none

abbrev Callees := List (String × Target)

/-- Source names and dispatch targets of the selected direct calls. -/
def callees (p : Checked) (q : CheckedProc) : Callees :=
  q.code.toList.filterMap fun
    | .step (.call name ..) .. =>
      (p.findProc? name).map fun callee => (callee.decl.sourceName,target name callee)
    | _ => none

def Callees.named? (calls : Callees) (name : String) : Option Target :=
  (calls.find? (·.1 == name)).map Prod.snd

/-- Select a candidate call from the body and check the actual method at that target.
    Graph readers can reuse an existing certificate for the same resolved procedure. -/
structure Caller (p : Checked) (q : CheckedProc) {κ : CheckedProc → Type}
    (check : (g : CheckedProc) → Option (κ g)) where
  calls : Callees := callees p q
  resolve : {dst : Target} → (m : Method p dst) → Option (κ m.proc) := fun m => check m.proc

theorem Method.runs (f : Method p dst) :
    Invoked p oracle e h dst args stop mem k ↔ Invocation p e.policy oracle f.proc (e.slots args) e.mem h stop mem k := by
  rcases f with ⟨name,proc,found,rfl⟩
  exact Dialogue.invoked_at found


theorem Method.invocation (f : Method p dst) :
    dst.invoke p policy oracle args m h stop mem k ↔ Invocation p policy oracle f.proc args m h stop mem k := by
  rcases f with ⟨name,proc,found,rfl⟩
  exact invoke_at found

theorem Method.execution (f : Method p dst) (plain : f.proc.decl.nativeLeaf = none) :
    dst.invoke p policy oracle args m h stop mem k ↔
      Provider.Execution p policy oracle (Machine.frame f.proc args) [] m h stop mem k := by
  simp only [f.invocation,Invocation,plain]

end Vive.Core.Reference.Library.Dialogue
