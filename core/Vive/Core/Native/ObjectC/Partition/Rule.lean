-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Partition.Plan
import Vive.C.Objects.Group.Bindings

namespace Vive.Core.Native.ObjectC.Partition
open Machine (Scope)
open Reference.ObjectCodec (parts)
open C.Objects.Group (Statement)

abbrev maps (l : Layout) (field offset : Nat) :=
  ((.scalar .boolean,offset),field) ∈ (parts l.shape).zip l.slots

inductive Rule (ctx : Scope) (p : Plan) (pc : Nat) (pins : List Nat) : Core.Op → Nat → Statement → Prop where
  | unpack (row : Layout) (decl : valid ctx row) (free : phase p pc = none) (opened : phase p y = some row) :
      Rule ctx p pc pins (.unpack row.owner row.slots) y (.atom (.jump (C.label y)))
  | pack (row : Layout) (decl : valid ctx row) (open_ : phase p pc = some row) (closed : phase p y = none) :
      Rule ctx p pc pins (.pack row.owner row.slots) y (.atom (.jump (C.label y)))
  | flag (row : Layout) (decl : valid ctx row) (open_ : phase p pc = some row) (next : phase p y = some row)
      (edit : row.owner ∉ pins) (slot : maps row field off) :
      Rule ctx p pc pins (.scalar field (.boolSet b)) y (.local_ (.flagField row.owner off b (C.label y)))

def check (ctx : Scope) (p : Plan) (pc : Nat) (pins : List Nat) (y : Nat) :
    (op : Core.Op) → (stmt : Statement) → Option (PLift (Rule ctx p pc pins op y stmt))
  | .unpack i fields,.atom (.jump label) =>
    match hit : phase p y with
    | none => none
    | some row =>
      if ok : valid ctx row ∧ phase p pc = none ∧ row.owner = i ∧ row.slots = fields ∧ C.label y = label then
        some ⟨by obtain ⟨yes,no,rfl,rfl,rfl⟩ := ok; exact .unpack row yes no hit⟩
      else none
  | .pack i fields,.atom (.jump label) =>
    match hit : phase p pc with
    | none => none
    | some row =>
      if ok : valid ctx row ∧ phase p y = none ∧ row.owner = i ∧ row.slots = fields ∧ C.label y = label then
        some ⟨by obtain ⟨yes,no,rfl,rfl,rfl⟩ := ok; exact .pack row yes hit no⟩
      else none
  | .scalar field (.boolSet b),.local_ (.flagField owner off value next) =>
    match hit : phase p pc with
    | none => none
    | some row =>
      if h : valid ctx row ∧ phase p y = some row ∧ row.owner ∉ pins ∧ maps row field off ∧
          row.owner = owner ∧ b = value ∧ C.label y = next then
        some ⟨by obtain ⟨ok,more,free,match_,rfl,rfl,rfl⟩ := h; exact .flag row ok hit more free match_⟩
      else none
  | _,_ => none

end Vive.Core.Native.ObjectC.Partition
