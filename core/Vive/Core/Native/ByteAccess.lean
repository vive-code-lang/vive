-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement
import Vive.Core.CByteIO
import Vive.Core.Optimize.BitDemand

namespace Vive.Core.Native.ByteAccess

open Vive.C (Statement go)

/-- A span preflight proves the address on the fitted path through the
    original loop. Value-width checks are independent of this proof. -/
inductive Bounds where
  | checked
  | proved
  | preflight (flag : String)

def Bounds.of (proved : Bool) (flag : Option String) : Bounds :=
  if proved then .proved else flag.elim .checked .preflight

private def Bounds.fits : Bounds → String → List String
  | .checked, test => [test]
  | .proved, _ => []
  | .preflight flag, test => ["(" ++ flag ++ " || " ++ test ++ ")"]

private def Bounds.short : Bounds → String → List String
  | .checked, test => [test]
  | .proved, _ => []
  | .preflight flag, test => ["(!" ++ flag ++ " && (" ++ test ++ "))"]

/-- The original operand retains its literal range proof. Counted lowering can
    supply a strength-reduced spelling for the same checked index. -/
structure Index where
  original : Arg
  expression : String
  bounds : Bounds

private def short? (view : String) (layout : ByteLayout) (i : Index) : Option String :=
  match i.original with
  | .lit n => (layout.literalEnd? n).map fun stop => view ++ ".len < UINT64_C(" ++ toString stop ++ ")"
  | .reg _ =>
    if layout == .u8 then some ("offset >= " ++ view ++ ".len") else
    let width := toString layout.bytes
    some (view ++ ".len < " ++ width ++ " || offset > " ++ view ++ ".len - " ++ width)

private def completed (test : List String) (code : String) (yes no : Nat) : Statement :=
  let success := code ++ " " ++ go yes
  if test.isEmpty then success else
    "if (!(" ++ String.intercalate " && " test ++ ")) " ++ go no ++ " " ++ success

def read (dst view : String) (i : Index) (layout : ByteLayout) (octets : Bool) (yes no : Nat) (window : Option BitDemand.Window := none) : Statement := Id.run do
  if !octets && layout == .u8 then
    let tests := i.bounds.fits (i.expression ++ " < " ++ view ++ ".len")
    return completed tests (dst ++ " = " ++ view ++ ".data[" ++ i.expression ++ "];") yes no
  let address := if octets then "((const uint8_t *)" ++ view ++ ".data + offset)" else view ++ ".data + offset"
  let some short := short? view layout i | return go no
  let guard := (i.bounds.short short).map fun (test : String) => ("  if (" ++ test ++ ") ") ++ go no
  let physical := window.map (·.layout) |>.getD layout
  let address := window.elim address fun w =>
    if w.offset == 0 then address else s!"({address}) + {w.offset}"
  let value := window.elim "value" fun w =>
    if w.shift == 0 then "value" else s!"(value << {w.shift})"
  return Statement.join "\n" <| (["{", "  const uint64_t offset = " ++ i.expression ++ ";"] : List Statement) ++
    guard ++ (readElement physical address).map Statement.text ++ ["  " ++ dst ++ " = " ++ value ++ "; " ++ go yes, "}"]

def write (view : String) (i : Index) (layout : ByteLayout) (value : String) (fits : Bool) (yes no : Nat) : Statement := Id.run do
  if layout == .u8 then
    let tests := i.bounds.fits (i.expression ++ " < " ++ view ++ ".len") ++
      (if fits then [] else [value ++ " <= UINT8_MAX"])
    return completed tests (view ++ ".data[" ++ i.expression ++ "] = (uint8_t)" ++ value ++ ";") yes no
  let some short := short? view layout i | return go no
  let tests := i.bounds.short short ++ (if fits then [] else (oversizedElement layout).toList)
  let guards := if tests.isEmpty then [] else ["  if (" ++ String.intercalate " || " tests ++ ") " ++ go no]
  return Statement.join "\n" <| (["{", "  const uint64_t offset = " ++ i.expression ++ ";",
    "  const uint64_t value = " ++ value ++ ";"] : List Statement) ++ guards ++
    (writeElement layout (view ++ ".data + offset")).map Statement.text ++ ["  " ++ go yes, "}"]

end Vive.Core.Native.ByteAccess
