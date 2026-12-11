-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Encoding
import Lean.Data.Json

/-! Checked declarations are also available through Lean's `ToJson` interface. -/
namespace Vive.Core.Declarations

private partial def asJson : JsonOutput.Value → Lean.Json
  | .null => .null
  | .boolean b => .bool b
  | .number n => Lean.toJson n
  | .string s => .str s
  | .array xs => .arr (xs.map asJson).toArray
  | .object xs => Lean.Json.mkObj (xs.map fun (k,v) => (k, asJson v))

private def fromOutput [JsonOutput.Encode α] (x : α) := asJson (JsonOutput.encode x)

instance : Lean.ToJson JsonOutput.Value := ⟨asJson⟩
instance : Lean.ToJson Formal := ⟨fromOutput⟩
instance : Lean.ToJson Procedure := ⟨fromOutput⟩
instance : Lean.ToJson ReadableField := ⟨fromOutput⟩
instance : Lean.ToJson Nominal := ⟨fromOutput⟩
instance : Lean.ToJson Interface := ⟨fromOutput⟩

end Vive.Core.Declarations
