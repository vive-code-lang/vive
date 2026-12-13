-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Reader
import Vive.C.Compaction.Into.Reader
import Vive.C.Resources.Registry

/-! A method that passes the drain to another worker passes one
    cursor. Its C declaration fixes the field and the reference types. -/
namespace Vive.C.Compaction.Drain

structure Types where
  cursor : Into.Types
  wrapperRef : String
  cursorRef : String
  deriving Repr,DecidableEq

def Layout (decls : List String) (t : Types) :=
  (Resources.read decls).types.lookup t.cursor.wrapper = some (.product ["vv_compact"]) ∧
    t.cursor.wrapper ≠ "vv_compact"

instance : Decidable (Layout ds t) := by unfold Layout; infer_instance

def References (decls : List String) (t : Types) :=
  Into.Aliases decls t.cursor (.view t.wrapperRef t.cursorRef)

instance : Decidable (References ds t) := by unfold References; infer_instance

/-- A call through the first parameter of a drain routes its sole field. -/
def Types.expand (t : Types) (w : Worker) : Worker :=
  if w.params.head?.any (fun v => v.ty == t.cursor.wrapper && v.pointer) then
    let route := fun ins => match ins with
      | Instruction.invoke fn ⟨a,b⟩ y n =>
        if a = Into.src then .apply_ fn [.addr a 1,.addr b] y n else ins
      | _ => ins
    { w with blocks := w.blocks.map fun (pc,op) => (pc,route op) }
  else w

end Vive.C.Compaction.Drain
