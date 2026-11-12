import Lean
open Lean

def main : IO Unit := do
  let inputs := ["{\"value\":\"\\ud83c\\udf4b\"}", "{\"value\":\"🍋\"}"]
  for input in inputs do
    match Json.parse input with
    | .error error => IO.println s!"parse error: {error}"
    | .ok value =>
      match value.getObjValAs? String "value" with
      | .error error => IO.println s!"field error: {error}"
      | .ok text => IO.println (toJson (text.toUTF8.data.toList.map UInt8.toNat)).compress
