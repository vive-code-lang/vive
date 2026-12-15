-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonInput

open Lean Vive

private def bytes (json : String) : Except String (List Nat) := do
  let text ← (← JsonInput.parse json).getStr?
  return text.toUTF8.data.toList.map UInt8.toNat

#guard (bytes "\"\\uD83c\\uDf4B\"").toOption == some [240,159,141,139]
#guard (bytes "\"\\uD800\\uDC00\\uDBFF\\uDFFF\"").toOption == some [240,144,128,128,244,143,191,191]
#guard (bytes "\"\\\\ud83c\\\\udf4b\"").toOption == some [92,117,100,56,51,99,92,117,100,102,52,98]

#guard (bytes "\"\\\\\\uD83C\\uDF4B\"").toOption == some [92,240,159,141,139]

-- A paired escape in an object key has the same identity as a literal scalar.
#guard (do (← JsonInput.parse "{\"\\uD83C\\uDF4B\":\"🍋\"}").getObjVal? "🍋" >>= Json.getStr?).toOption == some "🍋"

-- The decimal part stays exact beyond the range of binary64 integers.
#guard (do (← JsonInput.parse "-9007199254740993.137e-2").getNum?).toOption ==
  some (JsonNumber.mk (-9007199254740993137) 5)

-- A trailing comma is reported after both six-byte escapes.
#guard match JsonInput.parse "[\"\\uD83C\\uDF4B\",]", Json.parse "[\"\\uD83C\\uDF4B\",]" with
  | .error a, .error b => a == b
  | _, _ => false
