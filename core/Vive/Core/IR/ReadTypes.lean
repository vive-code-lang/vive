-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.IR.ReadMap

/-! The original and selected locations of a read have the same
    declared type and address a slot in the same storage frame. -/
namespace Vive.Core.ReadMap

def typeAt (slots : Array Slot) (i : Nat) := slots[i]?.map (·.ty)

def Preserves (slots : Array Slot) (rename : Nat → Nat) :=
  ∀ i, typeAt slots (rename i) = typeAt slots i

structure Typed (slots : Array Slot) (r : ReadMap) : Prop where
  places : Preserves slots r.slot
  words : Preserves slots r.word

theorem Typed.identity (slots : Array Slot) : Typed slots ⟨id,id⟩ :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem Preserves.width (typed : Preserves slots rename) (i) : rename i < slots.size ↔ i < slots.size := by
  have both := congrArg Option.isSome (typed i)
  by_cases old : i < slots.size <;> by_cases new_ : rename i < slots.size <;> simp_all [typeAt] <;> omega

theorem Typed.operand (typed : Typed slots r) (role) : Preserves slots (r.operand role) := by
  cases role <;> first | exact typed.places | exact fun _ => rfl

def window (r : ReadMap) (w : CallWindow) := {w with start := r.argument w.start,count := r.argument w.count}

theorem call (r : ReadMap) : r.operation (.call n ts args ws) = .call n ts args (ws.map r.window) := by
  simp [window,ReadMap.operation,ReadMap.operand,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id]
  exact List.map_id _

end Vive.Core.ReadMap
