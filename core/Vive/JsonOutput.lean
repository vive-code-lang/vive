-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput.Value
import Vive.Core.ByteLiterals.Hex
import Vive.Text.Escape
import Lean.Data.Json.Basic
import Std.Data.TreeMap.Basic

/-! Text rendering for checked compiler reports and package documents. -/
namespace Vive.JsonOutput

private def appendQuoted (out text : String) :=
  (Text.appendEscaped (!Text.needsJsonEscape ·) append (out.push '"') text).push '"'
where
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

private inductive Pending where
  | done
  | item (x : Lean.Json) (more : Pending)
  | field (key : String) (x : Lean.Json) (more : Pending)
  | close (delimiter : Char) (more : Pending)

/-- Visit children before their closing delimiter. Array order and
    descending object keys match `Lean.Json.compress`. -/
partial def document (j : Lean.Json) : String := write "" false (.item j .done)
where
  write (out : String) (comma : Bool) (pending : Pending) : String :=
    let emit (out : String) (x : Lean.Json) (tail : Pending) :=
      match x with
      | .null => write (out ++ "null") true tail
      | .bool b => write (out ++ toString b) true tail
      | .num n => write (out ++ toString n) true tail
      | .str s => write (appendQuoted out s) true tail
      | .arr items => write (out.push '[') false (items.foldr Pending.item (.close ']' tail))
      | .obj tree => write (out.push '{') false (tree.fold (fun acc k v => .field k v acc) (.close '}' tail))
    match pending with
    | .done => out
    | .close delimiter tail => write (out.push delimiter) true tail
    | .item x tail => emit (if comma then out.push ',' else out) x tail
    | .field key x tail =>
      let out := appendQuoted (if comma then out.push ',' else out) key
      emit (out.push ':') x tail

end Vive.JsonOutput
