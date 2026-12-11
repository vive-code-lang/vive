-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Encoding
import Vive.JsonInput.Tree

/-! The checked declaration interface and its structured types in Lean JSON. -/
namespace Vive.Core.Declarations

private def asJson : JsonOutput.Value → Lean.Json
  | .null => .null
  | .boolean b => .bool b
  | .number n => Lean.toJson n
  | .string s => .str s
  | .array xs => .arr (xs.map asJson).toArray
  | .object xs => Lean.Json.mkObj (xs.map fun f => (f.1, asJson f.2))
decreasing_by
  · decreasing_tactic
  · have := List.sizeOf_lt_of_mem ‹f ∈ xs›
    cases f
    simp at this ⊢
    omega

private def fromOutput [JsonOutput.Encode α] (x : α) := asJson (JsonOutput.encode x)

instance : Lean.ToJson JsonOutput.Value := ⟨asJson⟩
instance : Lean.ToJson Formal := ⟨fromOutput⟩
instance : Lean.ToJson Procedure := ⟨fromOutput⟩
instance : Lean.ToJson ReadableField := ⟨fromOutput⟩
instance : Lean.ToJson Nominal := ⟨fromOutput⟩
instance : Lean.ToJson Interface := ⟨fromOutput⟩

private def readType (j : Lean.Json) (read : JsonInput.Part j → Result Ty) : Result Ty := do
  let k ← j.getObjValAs? String "kind"
  let child := fun _ : Unit => do
    let some e := JsonInput.member j "element" | throw s!"missing element type of '{k}'"
    read e
  match k with
  | "word" => return .word
  | "bool" => return .boolean
  | "u8" => return .octet
  | "f32" => return .fp .binary32
  | "f64" => return .fp .binary64
  | "owner" => return .owner
  | "span" => return .span
  | "bytes" => return .bytes
  | "mutbytes" => return .mutbytes
  | "str" => return .host .text
  | "host-record" => return .host (.record (← j.getObjValAs? String "name"))
  | "host-slice" =>
    match ← child () with
    | .host .text => return .host (.slice .text)
    | .host (.record n) => return .host (.slice (.record n))
    | _ => throw "invalid checked host slice element"
  | "parameter" => return .var (← j.getObjValAs? String "name")
  | "nominal" =>
    let name ← j.getObjValAs? String "name"
    let some args := JsonInput.member j "arguments" | throw s!"missing type arguments of '{name}'"
    return .named name (← args.mapArray read (.error "expected an array of nominal type arguments"))
  | "view" | "mutview" => return .view (k == "mutview") (← child ())
  | "array" => return .array (← j.getObjValAs? Nat "count") (← child ())
  | "arrayPrefix" => return .arrayPrefix (← j.getObjValAs? Nat "count") (← child ())
  | "buffer" => return .buf (← child ())
  | "ref" => return .ref (← child ())
  | "slots" => return .slots (← child ())
  | "destinations" => return .destinations (← child ())
  | "destination" => return .destination (← child ())
  | "cell" => return .cell (← child ())
  | "compact" => return .compact (← child ())
  | "slice" => return .slice (← child ())
  | "mutslice" => return .named "mutslice" [← child ()]
  | _ =>
    if let some r := IntRep.ofName? k then return .ofIntDomain (.full r)
    if k.endsWith ">" then
      if let [kind,payload] := (k.dropRight 1).splitOn "<" then
        if kind == "range" then return .ofIntDomain (← IntDomain.parseRange (payload.splitOn ","))
        if kind == "bytes" || kind == "mutbytes" then
          if let some format := PackedFormat.parse? payload then
            return .packedBytes (kind == "mutbytes") format
    throw s!"unknown checked Core kind '{k}'"

/-- Read a projected Core type without erasing its storage layout or access mode. -/
def typeOfJson (j : Lean.Json) : Result Ty := readType j fun child => typeOfJson child.val
termination_by sizeOf j
decreasing_by exact child.property

end Vive.Core.Declarations
