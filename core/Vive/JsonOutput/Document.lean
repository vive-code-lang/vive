-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.Basic
import Vive.Core.ByteLiterals.Hex
import Vive.Text.Escape

namespace Vive.JsonOutput

private def appendContents (out text : String) :=
  Text.appendEscaped (!Text.needsJsonEscape ·) append out text
where
  @[inline] append (out : String) (c : Char) := match Text.quotePair? c with
    | some pair => out ++ pair
    | none =>
      if c.val < 32 then Core.ByteLiterals.appendHexByte (out ++ "\\u00") c.val.toUInt8
      else out.push c

def appendQuoted (out text : String) :=
  (appendContents (out.push '"') text).push '"'

/-- Arrays keep a cursor. Prepending fields reverses their traversal order. -/
private inductive Pending where
  | done
  | root (x : Lean.Json)
  | array (items : Array Lean.Json) (index : Nat) (more : Pending)
  | field (more : Pending) (key : String) (x : Lean.Json)
  | endObject (more : Pending)

private partial def render (ascending : Bool) (j : Lean.Json) : String := write "" false (.root j)
where
  write (out : String) (comma : Bool) (pending : Pending) : String :=
    let emit (out : String) (x : Lean.Json) (tail : Pending) :=
      match x with
      | .null => write (out ++ "null") true tail
      | .bool b => write (out ++ toString b) true tail
      | .num n => write (out ++ toString n) true tail
      | .str s => write (appendQuoted out s) true tail
      | .arr items => write (out.push '[') false (.array items 0 tail)
      | .obj .leaf => write (out ++ "{}") true tail
      | .obj (.node _ .leaf k v .leaf) => write (out.push '{') false (.field (.endObject tail) k v)
      | .obj tree =>
        let last := Pending.endObject tail
        write (out.push '{') false
          (if ascending then tree.revFold Pending.field last else tree.fold Pending.field last)
    match pending with
    | .done => out
    | .endObject tail => write (out.push '}') true tail
    | .root x => emit out x .done
    | .array items i tail =>
      if h : i < items.size then
        emit (if comma then out.push ',' else out) items[i] (.array items (i+1) tail)
      else write (out.push ']') true tail
    | .field tail key x =>
      let out := appendContents (if comma then out ++ ",\"" else out.push '"') key
      emit (out ++ "\":") x tail

/-- Compact UTF-8 JSON with descending keys, as in `Lean.Json.compress`. -/
def document := render false

/-- API replies and their semantic fingerprints use ascending object keys. -/
def canonical := render true

end Vive.JsonOutput
