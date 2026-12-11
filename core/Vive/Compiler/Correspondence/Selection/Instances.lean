-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Core.Instantiation.Callees

/-! Decode a proposed worker symbol and specialize its declared slot
    types before interpreting any of its instructions. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

abbrev Names := List (ProcInstance × String)

def instanceOf (named : Names) (symbol : String) : Option ProcInstance :=
  if named.isEmpty then some ⟨symbol,[]⟩
  else (named.find? (·.2 == symbol)).map Prod.fst

def symbolOf (named : Names) (i : ProcInstance) : Option String :=
  if named.isEmpty then if i.types.isEmpty then some i.name else none
  else named.lookup i

def decl (d : Proc) (inst : ProcInstance) (symbol : String) : Proc :=
  let slot := fun (s : Slot) => {s with ty := s.ty.subst (d.params.zip inst.types)}
  { d with name := symbol, params := [], args := d.args.map slot, locals := d.locals.map slot }

/-- The admitted member and body must describe the same call, including
    each formal's entry/exit occupancy and exact or alternative parents. -/
abbrev SameContract (signature body : Proc) :=
  signature.name = body.name ∧ signature.params = body.params ∧
  signature.args.length = body.args.length ∧
  (Link.places signature).take signature.args.length = (Link.places body).take body.args.length ∧
  signature.requiredReadOnly = body.requiredReadOnly ∧ signature.capabilities = body.capabilities ∧
  signature.nativeLeaf = body.nativeLeaf ∧ Link.SameBoundary id signature body

end Vive.Compiler.Correspondence.Selection
