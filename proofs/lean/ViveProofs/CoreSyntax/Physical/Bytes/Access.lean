-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Adjust

/-! Named reads and writes expand in the field-operand position.
    Both preserve the remaining operands and the control-flow suffix. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields ByteField)
open Header (bind_iff)

def atOffset (f : ByteField) := [toString f.offset,f.layout.spelling]

def Access (ls : List ByteFields) (cmd : String) (args : List String) (out : Option (List String)) :=
  match cmd,args with
  | "bytes.read",dst :: view :: ref_ :: tail =>
    if tail.head?.any actual then none = out else
    ∃ field, Address ls ref_ field ∧ field.map (fun f => dst :: view :: (atOffset f ++ tail)) = out
  | "bytes.write",view :: ref_ :: tail =>
    if tail.tail.head?.any actual then none = out else
    ∃ field, Address ls ref_ field ∧ field.map (fun f => view :: (atOffset f ++ tail)) = out
  | _,_ => none = out

theorem access_iff : ByteFields.fieldArgs? ls cmd args = .ok out ↔ Access ls cmd args out := by
  unfold ByteFields.fieldArgs? Access
  have eq : Vive.Source.Call.argument = actual := rfl
  split <;> simp_all [atOffset,pure,Except.pure]
  all_goals split <;> simp_all [bind_iff,pure,Except.pure,address_iff,atOffset]

theorem Address.read_access (h : Address ls key (some f)) (edges : tail.head?.any actual = false) :
    Access ls "bytes.read" (dst::view::key::tail) (some (dst::view::(atOffset f ++ tail))) := by
  simp only [Access,edges,Bool.false_eq_true,↓reduceIte]
  exact ⟨some f,h,rfl⟩

theorem Address.write_access (h : Address ls key (some f)) (edges : tail.tail.head?.any actual = false) :
    Access ls "bytes.write" (view::key::tail) (some (view::(atOffset f ++ tail))) := by
  simp only [Access,edges,Bool.false_eq_true,↓reduceIte]
  exact ⟨some f,h,rfl⟩

end ViveProofs.CoreSyntax.Physical.Bytes
