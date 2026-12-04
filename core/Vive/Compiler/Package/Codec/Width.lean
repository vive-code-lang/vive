-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson

namespace Vive
open Lean

private def bounded (j : Json) (limit : Nat) : Except String Nat := do
  let n ← j.getNat?
  unless n < limit do throw "integer outside its encoded width"
  return n

private instance : ToJson UInt8 := ⟨fun n => toJson n.toNat⟩
private instance : FromJson UInt8 := ⟨fun j => Nat.toUInt8 <$> bounded j 256⟩
private instance : ToJson UInt32 := ⟨fun n => toJson n.toNat⟩
private instance : FromJson UInt32 := ⟨fun j => Nat.toUInt32 <$> bounded j (2^32)⟩
private instance : ToJson (Fin n) := ⟨fun v => toJson v.val⟩
private instance : FromJson (Fin n) := ⟨fun j => do
  let v ← j.getNat?
  if h : v < n then return ⟨v,h⟩ else throw "index outside its encoded width"⟩

namespace Compiler.Package.WordCodec

/-- The writer encodes a word as decimal text. For syntax accepted by
    the general JSON reader, including hexadecimal, defer to that reader. -/
def read (j : Json) : Except String UInt64 :=
  if let .str text := j then
    if let some n := text.toNat? then
      if n < UInt64.size then .ok n.toUInt64 else fromJson? j
    else fromJson? j
  else fromJson? j

scoped instance : FromJson UInt64 := ⟨read⟩

end Compiler.Package.WordCodec
end Vive
