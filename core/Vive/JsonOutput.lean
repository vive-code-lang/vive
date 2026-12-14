-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput.Value
import Vive.Core.ByteLiterals.Hex
import Vive.Text.Escape
import Std.Data.TreeMap.Basic

/-! Text rendering for checked compiler reports. -/
namespace Vive.JsonOutput

private def appendQuoted (out text : String) :=
  (Text.appendEscaped plain append (out.push '"') text).push '"'
where
  @[inline] plain (c : Char) := c.val ≥ 32 && c != '"' && c != '\\'
  @[inline] append (out : String) (c : Char) := match Text.quotePair? c with
    | some pair => out ++ pair
    | none =>
      if c.val < 32 then Core.ByteLiterals.appendHexByte (out ++ "\\u00") c.val.toUInt8
      else out.push c

/-- Prepend ascending entries for descending display order, keeping the last value per key. -/
private def fields (xs : List (String × Value)) :=
  (Std.TreeMap.ofList xs).foldl (fun acc key value => (key,value) :: acc) []

private partial def format : Value → Std.Format
  | .null => "null"
  | .boolean b => toString b
  | .number n => toString n
  | .string s => appendQuoted "" s
  | .array xs => container "[" "]" (xs.map format)
  | .object xs => container "{" "}" <| (fields xs).map fun (k,v) =>
    .group (Std.Format.text (appendQuoted "" k ++ ":") ++ .line ++ format v)
where
  container (left right : String) (items : List Std.Format) :=
    Std.Format.bracket left (Std.Format.joinSep items (Std.Format.text "," ++ .line)) right

@[specialize] private def appendItems (emit : String → α → String) (out : String) : List α → String
  | [] => out
  | first :: rest => rest.foldl (fun acc item => emit (acc.push ',') item) (emit out first)

private partial def compact (out : String) : Value → String
  | .null => out ++ "null"
  | .boolean b => out ++ toString b
  | .number n => out ++ toString n
  | .string s => appendQuoted out s
  | .array xs => (appendItems compact (out.push '[') xs).push ']'
  | .object xs =>
    let emit := fun acc (k,v) => compact ((appendQuoted acc k).push ':') v
    (appendItems emit (out.push '{') (fields xs)).push '}'

def Value.pretty (v : Value) := (format v).pretty 80
def Value.compress (v : Value) := compact "" v

end Vive.JsonOutput
