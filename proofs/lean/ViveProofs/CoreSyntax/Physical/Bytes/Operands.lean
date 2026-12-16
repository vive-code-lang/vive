-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Adjust
import ViveProofs.CoreSyntax.Physical.Bytes.Access

/-! An operation substitutes extent candidates before projecting
    named fields. The resulting list keeps the whole suffix. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields)
open Header (bind_iff)

def Operands (ls : List ByteFields) (record : String → ByteFields.Receiver) (cmd : String) (args : List String) (out : Option (List String)) :=
  (¬Needed args ∧ Access ls cmd args out) ∨
    (Needed args ∧ ∃ next fields, Adjust ls record cmd args next ∧ Access ls cmd next fields ∧ some (fields.getD next) = out)

theorem operands_iff : ByteFields.operands? ls record cmd args = .ok out ↔ Operands ls record cmd args out := by
  unfold Operands
  by_cases active : Needed args
  · have hit := needed_iff.mpr active
    simp [ByteFields.operands?,hit,active,bind_iff,adjust_iff,access_iff,pure,Except.pure,and_assoc,exists_and_left]
  · have no := Bool.eq_false_iff.mpr (fun h => active (needed_iff.mp h))
    simp [ByteFields.operands?,no,active,access_iff]

@[simp] theorem needed_cons : Needed (w::ws) ↔ Ending w ∨ Needed ws := by simp [Needed]

theorem Collection.read_operands (h : Collection rows ls) (m : l ∈ ls) (member : f ∈ l.fields)
    (plain : ¬Needed (dst::view::tail)) (edges : tail.head?.any actual = false) :
    Operands ls rec_ "bytes.read" (dst::view::(l.name ++ "." ++ f.name)::tail)
      (some (dst::view::(atOffset f ++ tail))) := by
  have notExtent := h.field_plain m member
  exact .inl ⟨by simpa [notExtent] using plain,(h.address m member).read_access edges⟩

theorem Collection.write_operands (h : Collection rows ls) (m : l ∈ ls) (member : f ∈ l.fields)
    (plain : ¬Needed (view::tail)) (edges : tail.tail.head?.any actual = false) :
    Operands ls rec_ "bytes.write" (view::(l.name ++ "." ++ f.name)::tail)
      (some (view::(atOffset f ++ tail))) := by
  have notExtent := h.field_plain m member
  exact .inl ⟨by simpa [notExtent] using plain,(h.address m member).write_access edges⟩

theorem Collection.set_extent (h : Collection rows ls) (m : l ∈ ls) (known : receiver l.name = .layout) :
    Operands ls receiver "set" [dst,l.name ++ ".extent"] (some [dst,toString l.extent]) :=
  .inr ⟨⟨_,by simp,(h.owner m).1⟩,_,none,⟨_,h.extent m known,rfl⟩,rfl,rfl⟩

end ViveProofs.CoreSyntax.Physical.Bytes
