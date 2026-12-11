-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.Printer

namespace Vive.Surface.Driver
open Lean

private def apiHexEscape (out : String) (n : Nat) : String :=
  (out ++ "\\u").push (Nat.digitChar (n / 4096)) |>.push (Nat.digitChar (n / 256 % 16))
      |>.push (Nat.digitChar (n / 16 % 16)) |>.push (Nat.digitChar (n % 16))

private def apiQuote (out text : String) : String :=
  (text.foldl (init := out.push '"') fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | '\x08' => acc ++ "\\b"
    | '\x0c' => acc ++ "\\f"
    | c =>
      let n := c.toNat
      if n < 32 || 127 ≤ n then
        if n ≤ 0xffff then apiHexEscape acc n
        else
          let scalar := n - 0x10000
          apiHexEscape (apiHexEscape acc (0xd800 + scalar / 1024)) (0xdc00 + scalar % 1024)
      else acc.push c).push '"'

private structure ApiFormat where
  quote : String → String → String
  comma : String
  colon : String

/-- Object keys are already ordered by the JSON tree. Both API encodings
    traverse it in ascending order and preserve array order. -/
private partial def writeApi (fmt : ApiFormat) (out : String) : Json → String
  | .obj fields =>
    let (out, _) := fields.fold (fun (acc, first) k v =>
      let acc := if first then acc else acc ++ fmt.comma
      (writeApi fmt (fmt.quote acc k ++ fmt.colon) v, false)) (out.push '{', true)
    out.push '}'
  | .arr entries =>
    let (out, _) := entries.foldl (fun (acc, first) v =>
      (writeApi fmt (if first then acc else acc ++ fmt.comma) v, false)) (out.push '[', true)
    out.push ']'
  | .str text => fmt.quote out text
  | .num n => out ++ n.toString
  | .bool b => out ++ toString b
  | .null => out ++ "null"

/-- The semantic interface uses compact JSON with unescaped Unicode. -/
def canonicalJson (j : Json) : String :=
  writeApi ⟨fun out s => Json.renderString s out, ",", ":"⟩ "" j

/-- The public API command prints spaced, ASCII-only JSON. -/
def apiStdout (j : Json) : String :=
  writeApi ⟨apiQuote, ", ", ": "⟩ "" j

end Vive.Surface.Driver
