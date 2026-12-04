-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Ambient.Reader
import Vive.Core.Reference.Ambient.Half
import Vive.C.Floating.Ambient.Half

/-!
# Verifying a binary16 leaf in the emitted C unit

The reader matches the source operation to the direction and
policy of the parsed adapter and checks the complete argument row.
It retains symbol resolution within the supplied definitions.
-/

namespace Vive.Core.Native.FloatingC.Ambient.Half

open C.Floating.Ambient.Half (Adapter read)
open Reference.Ambient.Half (cast?)

abbrev Index (ts : List String) := C.Scalar.DefinitionIndex (read ts) ts
abbrev resolve (ts : List String) := C.Floating.Ambient.resolveWith (read ts) Adapter.name ts

structure Certificate (p : Checked) (texts : List String) (name symbol : String) where
  proc : CheckedProc
  selected : p.findProc? name = some proc
  op : AmbientOp
  declared : proc.decl.nativeLeaf = some (.ambient op)
  adapter : Adapter
  resolved : resolve texts symbol = some adapter
  operation : cast? op = some adapter.method
  shape : FrameShape proc.decl adapter.method.inputs adapter.method.outputs

theorem Certificate.definition (c : Certificate p texts name symbol) :
    ∃ text ∈ texts, read texts text = some c.adapter ∧ c.adapter.name = symbol :=
  C.Floating.Ambient.definition_of_resolve c.resolved

def inspect (p : Checked) (texts : List String) (name symbol : String) (index : Index texts) :
    Result (Certificate p texts name symbol) := do
  let some ⟨proc,selected⟩ := (p.findProc? name).attach | throw s!"{name}: missing binary16 declaration"
  match decl : proc.decl.nativeLeaf with
  | some (.ambient op) =>
    let some ⟨a,got⟩ := (index.get (·.name) symbol).attach | throw s!"{name}: missing binary16 adapter"
    if h : cast? op = some a.method ∧ FrameShape proc.decl a.method.inputs a.method.outputs then
      return ⟨proc,selected,op,decl,a,(index.first (·.name) symbol).symm.trans got,h.1,h.2⟩
    throw s!"{name}: mismatched binary16 operation or signature"
  | _ => throw s!"{name}: expected an ambient declaration"

end Vive.Core.Native.FloatingC.Ambient.Half
