-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Structured compiler reports for declaration queries and proof readers. -/
namespace Vive.JsonOutput

inductive Value where
  | null | boolean (b : Bool) | number (n : Int) | string (s : String)
  | array (items : List Value) | object (fields : List (String × Value))
  deriving Inhabited

export Value (object)

class Encode (α : Type) where
  encode : α → Value
export Encode (encode)

instance : Encode Value := ⟨id⟩
instance : Encode String := ⟨.string⟩
instance : Encode Nat := ⟨fun n => .number n⟩
instance : Encode Int := ⟨.number⟩
instance : Encode Bool := ⟨.boolean⟩
instance [Encode α] : Encode (Option α) := ⟨fun x => x.elim .null encode⟩
instance [Encode α] : Encode (List α) := ⟨fun xs => .array (xs.map encode)⟩
instance [Encode α] : Encode (Array α) := ⟨fun xs => encode xs.toList⟩
instance [Encode α] [Encode β] : Encode (α × β) := ⟨fun (a,b) => .array [encode a, encode b]⟩

end Vive.JsonOutput
