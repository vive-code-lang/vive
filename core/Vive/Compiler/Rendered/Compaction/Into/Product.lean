-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Product
import Vive.Compiler.Rendered.Compaction.Into.Source
import Vive.C.Compaction.Into.Reader

/-! Check a complete consuming worker and its nested finish function
in a single compiler product. The release and view forms also name the
corresponding runtime operations in the parsed instructions. -/
namespace Vive.Compiler.Rendered.Compaction.Into
open Core
open C.Compaction.Into (Method)
open C.Compaction (Worker)
variable {l : Native.Lowering} {out : Emitted l}

def Types.native (t : Types) (l : Native.Lowering) : C.Compaction.Into.Types :=
  ⟨l.layout.ctype t.element,l.layout.ctype t.wrapper,(l.layout.hostBinding t.element).isSome⟩

def Kind.native (k : Kind) (t : Types) (l : Native.Lowering) : Method :=
  match k with
  | .begin_ => .begin_
  | .query .length => .count (l.layout.ctype (.ref t.wrapper)) (l.layout.ctype (.ref (.compact t.element)))
  | .query (.pop b) => .take b
  | .view => .view (l.layout.ctype (.ref t.wrapper)) (l.layout.ctype (.ref (.compact t.element)))
  | .release => .release
  | .recover fn => .recover (l.toModule.symbol fn)

def catalog (i : Index out) : C.Compaction.Lookup := i.get (·.name)

abbrev Definition (index : Index out) (symbol : String) :=
  {d : C.Scalar.Worker.DefinitionWith C.Compaction.worker out.unit.definitions symbol // catalog index symbol = some d.worker}

structure Helper (index : Index out) (types : C.Compaction.Into.Types) (sym : String) where
  found : Definition index sym
  plan : C.Compaction.Finish.Plan
  form : C.Compaction.Finish.Form found.val.worker plan
  element : plan.type_ = types.element
  copy : plan.copy = types.copy

def Child (index : Index out) (types : C.Compaction.Into.Types) : Method → Type
  | .recover sym => Helper index types sym
  | _ => Unit

def helper? (index : Index out) (types : C.Compaction.Into.Types) (sym : String) : Option (Helper index types sym) := do
  let fn ← index.worker sym
  let p ← C.Compaction.Finish.certify fn.val.worker types.element types.copy
  return ⟨fn,p.val,p.property.1,p.property.2.1,p.property.2.2⟩

def child? (index : Index out) (types : C.Compaction.Into.Types) : (m : Method) → Option (Child index types m)
  | .recover sym => helper? index types sym
  | .begin_ | .take _ | .count .. | .view .. | .release => some ()

structure Image (g : Checked) (l : Native.Lowering) (name : String) where
  input : Source g name
  product : Emitted l
  index : Index product
  definition : Definition index (l.toModule.symbol name)
  declarations : C.Compaction.Into.Declarations product.unit.declarations (input.types.native l) (input.kind.native input.types l)
  form : C.Compaction.Into.Form definition.val.worker (input.types.native l) (input.kind.native input.types l)
  child : Child index (input.types.native l) (input.kind.native input.types l)

def read (i : Source g name) (out : Emitted l) (index : Index out) : Option (Image g l name) := do
  let types := i.types.native l
  let m := i.kind.native i.types l
  if decls : C.Compaction.Into.Declarations out.unit.declarations types m then
    let defn ← index.worker (l.toModule.symbol name)
    let form ← C.Compaction.Into.certify defn.val.worker types m
    let child ← child? index types m
    return ⟨i,out,index,defn,decls,form.down,child⟩
  none

def images (index : Index out) (inputs : List (Σ name,Source g name)) : List (Σ name,Image g l name) :=
  inputs.filterMap fun i => (read i.2 out index).map (⟨i.1,·⟩)

variable (i : Image g l name)

abbrev Image.worker : C.Compaction.Worker := i.definition.val.worker
abbrev Image.lookup := catalog i.index

def Image.body (kind : i.input.kind = m) : Meaning g i.input.proc m := kind ▸ i.input.body

theorem Image.implements (kind : i.input.kind = m) :
    C.Compaction.Into.Form i.worker (i.input.types.native l) (m.native i.input.types l) := kind ▸ i.form

def Image.callee (kind : i.input.kind = .recover fn) :
    Helper i.index (i.input.types.native l) (l.toModule.symbol fn) :=
  show Child i.index (i.input.types.native l) ((Kind.recover fn).native i.input.types l) from kind ▸ i.child

end Vive.Compiler.Rendered.Compaction.Into
