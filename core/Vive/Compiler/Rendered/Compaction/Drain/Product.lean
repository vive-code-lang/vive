-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Drain.Target
import Vive.Compiler.Rendered.Compaction.Into.Product

/-! The expanded worker comes from a complete parsed definition.
Each lookup in its call chain resolves a definition in the same
issued translation unit. -/
namespace Vive.Compiler.Rendered.Compaction.Drain
open Core
open C.Compaction (Worker Lookup)
variable {l : Native.Lowering} {out : Emitted l}

def catalog (i : Index out) (types : NativeTypes) : Lookup := fun name => (Into.catalog i name).map types.expand

theorem origin_of_lookup (i : Index out) (hit : catalog i t n = some w) :
    ∃ txt ∈ out.unit.definitions, (C.Compaction.worker txt).map t.expand = some w := by
  obtain ⟨raw,h,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨row,entry,rfl⟩ := Option.map_eq_some'.mp h
  have seen := i.selected entry
  exact ⟨row.1,seen.1,by rw [seen.2.1]; rfl⟩

abbrev registry (out : Emitted l) := C.Resources.read out.unit.declarations

structure Image (g : Checked) (l : Native.Lowering) (name : String) (ordered := false) where
  input : Source g name
  product : Emitted l
  index : Index product
  definition : Into.Definition index (l.toModule.symbol name)
  declarations : Declarations product.unit.declarations (input.types.native l) input.kind
  cert : Target (registry product) l input.types (catalog index (input.types.native l))
    ((input.types.native l).expand definition.val.worker) input.kind ordered

def read (index : Index out) (input : Source g name) (ordered := false) : Option (Image g l name ordered) := do
  let t := input.types.native l
  if ok : Declarations out.unit.declarations t input.kind then
    let defn ← index.worker (l.toModule.symbol name)
    let cert ← inspect? (registry out) l input.types (catalog index t) (t.expand defn.val.worker) input.kind ordered
    return ⟨input,out,index,defn,ok,cert⟩
  none

def images (index : Index out) (g : Checked) (names : List String) : List (Σ name,Image g l name) :=
  names.filterMap fun name => do return ⟨name,← read index (← source g name)⟩

variable (im : Image g l name ordered)

abbrev Image.types := im.input.types.native l
abbrev Image.worker := im.types.expand im.definition.val.worker
abbrev Image.lookup := catalog im.index im.types
abbrev Image.registry := Drain.registry im.product

def Image.body (method : im.input.kind = k) : Meaning g im.input.proc k := method ▸ im.input.body
def Image.implements (method : im.input.kind = k) :
    Target im.registry l im.input.types im.lookup im.worker k ordered := method ▸ im.cert

theorem Image.origin :
    g.findProc? name = some im.input.proc ∧ Frame g im.input.proc im.input.types im.input.kind ∧
    l.render = .ok im.product.unit ∧ im.definition.val.text ∈ im.product.unit.definitions ∧
    C.Compaction.worker im.definition.val.text = some im.definition.val.worker ∧
    im.definition.val.worker.name = l.toModule.symbol name ∧ im.lookup (l.toModule.symbol name) = some im.worker ∧
    Declarations im.product.unit.declarations im.types im.input.kind := by
  refine ⟨im.input.found,im.input.frame,im.product.issued,im.definition.val.member,im.definition.val.parsed,
    im.definition.val.named,?_,im.declarations⟩
  rw [Image.lookup,catalog,im.definition.property]
  rfl

theorem Image.invoked (hit : im.lookup sym = some child) :
    ∃ txt ∈ im.product.unit.definitions, (C.Compaction.worker txt).map im.types.expand = some child :=
  origin_of_lookup im.index hit

end Vive.Compiler.Rendered.Compaction.Drain
