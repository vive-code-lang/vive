-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Edges
import Vive.Core.CByteIO
import Vive.Core.IR.Word
import Vive.Core.Optimize.BitDemand.Plan

namespace Vive.Core.Native

open Vive.C (Statement go)

/-- A fitted address can omit its bound. Value-width checks are independent. -/
inductive AccessBounds where
  | checked
  | proved

def AccessBounds.of (proved : Bool) : AccessBounds := if proved then .proved else .checked

def AccessBounds.tests : AccessBounds → String → List String
  | .checked, test => [test]
  | .proved, _ => []

namespace ByteAccess

/-- The original operand retains its literal range proof. Counted lowering can
    supply a strength-reduced spelling for the same checked index. -/
structure Index where
  original : IR.Arg
  expression : String
  bounds : AccessBounds

private def short? (view : String) (layout : ByteLayout) (i : Index) : Option String :=
  match i.original with
  | .lit n => (layout.literalEnd? n).map fun stop => view ++ ".len < UINT64_C(" ++ toString stop ++ ")"
  | .reg _ =>
    if layout == .u8 then some ("offset >= " ++ view ++ ".len") else
    let width := toString layout.bytes
    -- Expose the invariant maximum start to the host compiler. Never
    -- subtract from a short descriptor or add to an untrusted offset.
    some (view ++ ".len < " ++ width ++ " || offset > " ++ view ++ ".len - " ++ width)

private def completed (test : List String) (code : String) (yes no : Nat) : Statement :=
  let edges : Edges := ⟨yes,no⟩
  if test.isEmpty then edges.success code else edges.guarded (String.intercalate " && " test) code

def read (dst view : String) (i : Index) (f : BitDemand.Footprint) (octets : Bool) (yes no : Nat) : Statement := Id.run do
  let layout := f.logical
  if !octets && layout == .u8 then
    let tests := i.bounds.tests (i.expression ++ " < " ++ view ++ ".len")
    return completed tests (dst ++ " = " ++ view ++ ".data[" ++ i.expression ++ "];") yes no
  let address := if octets then "((const uint8_t *)" ++ view ++ ".data + offset)" else view ++ ".data + offset"
  let some short := short? view layout i | return go no
  let guard := (i.bounds.tests short).map fun (test : String) => ("  if (" ++ test ++ ") ") ++ go no
  let address := if f.offset == 0 then address else s!"({address}) + {f.offset}"
  let value := if f.shift == 0 then "value" else s!"(value << {f.shift})"
  return Statement.join "\n" <| (["{", "  const uint64_t offset = " ++ i.expression ++ ";"] : List Statement) ++
    guard ++ (readElement f.layout address).map Statement.text ++ ["  " ++ dst ++ " = " ++ value ++ "; " ++ go yes, "}"]

def write (view : String) (i : Index) (layout : ByteLayout) (value : String) (fits : Bool) (yes no : Nat) : Statement := Id.run do
  if layout == .u8 then
    let tests := i.bounds.tests (i.expression ++ " < " ++ view ++ ".len") ++
      (if fits then [] else [value ++ " <= UINT8_MAX"])
    return completed tests (view ++ ".data[" ++ i.expression ++ "] = (uint8_t)" ++ value ++ ";") yes no
  let some short := short? view layout i | return go no
  let tests := i.bounds.tests short ++ (if fits then [] else (oversizedElement layout).toList)
  let guards := if tests.isEmpty then [] else ["  if (" ++ String.intercalate " || " tests ++ ") " ++ go no]
  return Statement.join "\n" <| (["{", "  const uint64_t offset = " ++ i.expression ++ ";",
    "  const uint64_t value = " ++ value ++ ";"] : List Statement) ++ guards ++
    (writeElement layout (view ++ ".data + offset")).map Statement.text ++ ["  " ++ go yes, "}"]

end ByteAccess
end Vive.Core.Native
