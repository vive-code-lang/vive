-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Encoding
import Vive.Core.Aliases
import Vive.JsonInput.Tree

/-! The checked declaration interface and its structured types in Lean JSON. -/
namespace Vive.Core.Declarations

def InputUse.writes (inputs : InputUse) : List (String × Lean.Json) :=
  let positions := fun key (xs : List Nat) => if xs.isEmpty then [] else [(key,Lean.toJson xs)]
  positions "bodyBankWrites" inputs.bankWrites ++ positions "bodyScalarWrites" inputs.scalarWrites ++
    positions "bodyOwnerWrites" inputs.ownerWrites ++ positions "bodyDescriptorWrites" inputs.descriptorWrites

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

open Lean in
def ApplicationReview.fields [ToJson ReadTrigger] (r : ApplicationReview) (position : Option Nat) :
    List (String × Json) :=
  match r.paths? position with
  | none => []
  | some scopes =>
    let paths := (scopes.mergeSort fun a b => compare a b != .gt).eraseReps
    [("reachable",toJson false)] ++ if paths.isEmpty then [] else [("checkedBy",toJson paths)]

open Lean in
/-- An executable sharing or read duty subsumes the corresponding caller condition. -/
def applicationRequirements [ToJson ReadTrigger] (number : Int → Json) (review : ApplicationReview)
    (uses : List Requirements.Use) (forwarded : List InputDuty) : List Json :=
  let duties := uses.map fun u => asJson number (applicationRequirement u)
  if forwarded.isEmpty then duties else
  let shared := uses.filterMap fun u => match u.goal with
    | .sharedBank _ i => some i | _ => none
  let required := forwarded.filterMap fun
    | .ownerRead none i => if (review.paths? (some i)).isNone then some i else none
    | _ => none
  let read := fun (kind : String) (input position : Nat) => some <| Json.mkObj [
    ("kind",toJson kind),("position",toJson position),("ifReadOnly",toJson input)]
  duties ++ forwarded.filterMap fun
    | .retained input position => some <| Json.mkObj [
        ("kind",toJson "retained"),("position",toJson position),("ifCaptured",toJson input)]
    | .sharedBank input position =>
      if shared.contains position then none else some <| Json.mkObj [
        ("kind",toJson "sharedBank"),("position",toJson position),("ifShared",toJson input)]
    | .readOnly input position => read "readOnly" input position
    | .ownerRead (some input) position =>
      if required.contains position then none else read "ownerRead" input position
    | .ownerRead none position => some <| Json.mkObj <|
      ("kind",toJson "ownerRead") :: ("position",toJson position) :: review.fields (some position)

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
