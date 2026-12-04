-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Compaction.Finish
import Vive.C.Compaction.Finish.Reader

/-! Pair the source finish loop with a complete named definition in one
emitted translation unit. The source element type supplies the expected
C element type and selects a typed assignment or an opaque byte copy. -/
namespace Vive.Compiler.Rendered.Compaction
open Core

def Signature (q : CheckedProc) (elem : Ty) : Prop :=
  q.decl.args.map (fun s => (s.ty,s.live)) = [(.compact elem,true),(.buf elem,false)] ∧
    q.decl.locals.map (·.ty) = [elem]

instance : Decidable (Signature q t) := inferInstanceAs (Decidable (_ ∧ _))

structure Source (g : Checked) (name : String) where
  proc : CheckedProc
  elem : Ty
  lookup : g.findProc? name = some proc
  fields : Signature proc elem
  body : Reference.Library.Compaction.Finish.Certificate proc

def source (g : Checked) (name : String) : Option (Source g name) := do
  match hit : g.findProc? name with
  | none => none
  | some q =>
    let .compact ty := (← q.decl.args.head?).ty | none
    if sig : Signature q ty then
      let c ← Reference.Library.Compaction.Finish.certify? q
      return ⟨q,ty,hit,sig,c.down⟩
    else none

structure Image (g : Checked) (l : Native.Lowering) (name : String) where
  input : Source g name
  product : Emitted l
  definition : C.Scalar.Worker.DefinitionWith C.Compaction.worker product.unit.definitions (l.toModule.symbol name)
  plan : C.Compaction.Finish.Plan
  form : C.Compaction.Finish.Form definition.worker plan
  element : plan.type_ = l.layout.ctype input.elem
  copy : plan.copy = (l.layout.hostBinding input.elem).isSome

abbrev Index (out : Emitted l) := C.Scalar.DefinitionIndex C.Compaction.worker out.unit.definitions

def read (inp : Source g name) (out : Emitted l) (index : Index out) : Option (Image g l name) := do
  let defn ← index.worker (l.toModule.symbol name)
  let plan ← C.Compaction.Finish.certify defn.val.worker (l.layout.ctype inp.elem) (l.layout.hostBinding inp.elem).isSome
  return ⟨inp,out,defn.val,plan.val,plan.property.1,plan.property.2.1,plan.property.2.2⟩

def sources (g : Checked) (target : Checked) : List (Σ name,Source g name) :=
  target.procs.filterMap fun q => do
    let .compact _ := (←q.decl.args.head?).ty | none
    let name := q.decl.name
    return ⟨name,← source g name⟩

def readAll {l : Native.Lowering} {emitted : Emitted l} (targets : List (Σ name,Source g name)) (index : Index emitted) :
    List (Σ name,Image g l name) :=
  targets.filterMap fun src => (read src.2 emitted index).map (⟨src.1,·⟩)

def images (g : Checked) (l : Native.Lowering) (targets : List (Σ name,Source g name))
    (emitted : Emitted l) : List (Σ name,Image g l name) :=
  readAll targets (C.Scalar.DefinitionIndex.prepare C.Compaction.worker emitted.unit.definitions)

end Vive.Compiler.Rendered.Compaction
