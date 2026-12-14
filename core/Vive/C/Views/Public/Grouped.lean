-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Tokens
import Vive.C.Views.Public.Signature
import Vive.C.Views.Public.Guards
import Vive.C.Views.Grouped

/-! The grouped result preflight recognizes ascending and descending
    result-pointer order using unsigned byte offsets. Match the exact
    addresses, offsets and width before interpreting the fast arm.
    The other arm uses the ordinary range reader. -/
namespace Vive.C.Views.Public.Parser
open Scalar (Tokens)

private def address (name : String) : Tokens := [.symbol "(",.name "uintptr_t",.symbol ")",.name name]

private def literal (n : Nat) : Tokens := [.name "UINT64_C",.symbol "(",.number n,.symbol ")"]

private def order (names : List String) (group_ : String) (ts : Tokens) : Option Tokens := do
  let first :: rest := names | none
  guard (!rest.isEmpty)
  let tests := rest.zipIdx.map fun (key,i) =>
    address key ++ [.symbol "=="] ++ address first ++ [.symbol "+"] ++ literal (8*(i+1))
  let pred_ := List.intercalate [.symbol "&&"] tests
  ts.dropPrefix? ([.name "if",.symbol "("] ++ pred_ ++ [.symbol ")",.name group_,.symbol "=",.name first,.symbol ";"])

private def blockSize (group_ : String) (n : Nat) : Tokens :=
  [.name group_,.symbol ","] ++ literal (8*n)

/-- The fast arm tests the single input against the whole block. The
    sentinel for the block can only be read from its pointer and width. -/
private def fastExtent (extent : Guards.Extent) (size : Nat) (group_ : String) (ts : Tokens) : Option (Region × Tokens) := do
  if let some tail := ts.dropPrefix? (blockSize group_ size) then return (.result 0,tail)
  let (r,tail) ← extent ts
  guard (r matches .view ..)
  return (r,tail)

def grouped (slot : Nat) (edit : Bool) (names : List String) (guards : Guards.Reader) (ts : Tokens)
    (read := Guards.Reader.parse) :
    Option (Grouped × List String × List Nat × List Test × Tokens) := do
  let .name "const" :: .name "uint64_t" :: .symbol "*" :: .name group_ :: .symbol "=" ::
    .name "NULL" :: .symbol ";" :: ts := ts | none
  guard (Scalar.Lexer.identifier group_)
  let .name "else" :: ts ← order names group_ ts | none
  let ts ← order names.reverse group_ ts
  let gate := [.name "if",.symbol "(",.name "vv_byte_range_valid",.symbol "("] ++
    blockSize group_ names.length ++ [.symbol ")",.symbol ")",.symbol "{"]
  let ts ← ts.dropPrefix? gate
  let fast := { guards with bytes := fastExtent guards.bytes names.length group_ }
  let ([],geometry,tests,.symbol "}" :: .name "else" :: .symbol "{" :: ts) := read fast ts | none
  let g := Grouped.mk slot edit names.length
  guard (tests == [⟨.valid g.view,false⟩,⟨.apart g.view (.result 0),false⟩])
  let (cached,shape,ordinary,.symbol "}" :: tail) := read guards ts | none
  guard (geometry == shape)
  return (g,group_::cached,shape,ordinary,tail)

private def byteGroup (sig : Signature) (reject : Guards.Reject) (ts : Tokens) := do
  let .name "const" :: _ := ts | none
  guard sig.result.isNone
  let [.view slot edit] := regions (sig.inputs.map Input.kind) 0 | none
  let (g,ids,_,tests,tail) ← grouped slot edit (sig.outputs.map Scalar.Variable.name) {bytes := extent sig, reject} ts
  return (g,ids,tests,tail)

def tests (sig : Signature) (reject : Guards.Reject) (ts : Tokens) : Option Grouped × List String × List Test × Tokens :=
  match byteGroup sig reject ts with
  | some (g,rest) => (some g,rest)
  | none => (none,Guards.parse (extent sig) reject ts)

end Vive.C.Views.Public.Parser
