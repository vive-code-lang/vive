-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Encoding
import Vive.Core.Aliases
import Vive.JsonInput.Tree

/-! The checked declaration interface and its structured types in Lean JSON. -/
namespace Vive.Core.Declarations

def InputUse.writes (inputs : InputUse) : List (String × Lean.Json) :=
  let positions := fun key (xs : List Nat) => if xs.isEmpty then [] else [(key,Lean.toJson xs)]
  positions "bodyBankWrites" inputs.bankWrites ++ positions "bodyScalarWrites" inputs.scalarWrites ++
    positions "bodyOwnerWrites" inputs.ownerWrites

def asJson (number : Int → Lean.Json) : JsonOutput.Value → Lean.Json
  | .null => .null
  | .boolean b => .bool b
  | .number n => number n
  | .string s => .str s
  | .array xs => .arr (xs.map (asJson number)).toArray
  | .object xs => Lean.Json.mkObj (xs.map fun f => (f.1, asJson number f.2))
decreasing_by
  · decreasing_tactic
  · have := List.sizeOf_lt_of_mem ‹f ∈ xs›
    cases f
    simp at this ⊢
    omega

private def fromOutput [JsonOutput.Encode α] (x : α) := asJson Lean.toJson (JsonOutput.encode x)

instance : Lean.ToJson JsonOutput.Value := ⟨asJson Lean.toJson⟩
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
  if let some t := TypeExpr.builtinAtom k then return t
  match k with
  | "host-record" => return .host (.record (← j.getObjValAs? String "name"))
  -- The interface records the physical slice kind explicitly.
  | "slice" => return .slice (← child ())
  | "host-slice" =>
    let .host (.slice e) := Ty.sharedSlice (← child ()) | throw "invalid checked host slice element"
    return .host (.slice e)
  | "parameter" => return .var (← j.getObjValAs? String "name")
  | "domain" =>
    let name ← j.getObjValAs? String "name"
    let spec ← match JsonInput.member j "storage" with
      | some rep => pure [← rep.val.getStr?]
      | none => do
        let (lo,hi) ← j.getObjValAs? (Int × Int) "bounds"
        pure [toString lo,"..=",toString hi]
    return .integer (← IntType.declared name spec)
  | "nominal" =>
    let name ← j.getObjValAs? String "name"
    let some args := JsonInput.member j "arguments" | throw s!"missing type arguments of '{name}'"
    return .named name (← args.mapArray read (.error "expected an array of nominal type arguments"))
  | "array" => return .array (← j.getObjValAs? Nat "count") (← child ())
  | "arrayPrefix" => return .arrayPrefix (← j.getObjValAs? Nat "count") (← child ())
  | _ =>
    if let some make := TypeExpr.builtinUnary k then return make (← child ())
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
