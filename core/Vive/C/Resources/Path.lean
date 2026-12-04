-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Destructors

/-! Typed projections within an element. A path names the same
subobject in the descent and its corresponding offsetof. -/
namespace Vive.C.Resources

inductive Selector where
  | field (index : Nat)
  | item (index : Nat)
  deriving DecidableEq,Repr

def Selector.render : Selector → String
  | .field i => "f" ++ toString i
  | .item i => "data[" ++ toString i ++ "]"

abbrev Path := List Selector

def Path.render (path : Path) := String.intercalate "." (path.map Selector.render)

private def select : Scalar.Tokens → Option (Selector × Scalar.Tokens)
  | .symbol "." :: .name "data" :: .symbol "[" :: .number num :: .symbol "]" :: ts =>
    some (.item num,ts)
  | .symbol "." :: .name id :: ts => do
    let n ← (id.drop 1).toNat?
    let key := Selector.field n
    guard (key.render = id)
    return (key,ts)
  | _ => none

def Path.read (ts : Scalar.Tokens) := Destructors.actions select ts.length ts

def Selector.ordinal : Selector → Nat
  | .field n | .item n => n

def Path.pointer (text : String) : Option Path := do
  let (path,tail) := Path.read (← Scalar.Lexer.tokenize text)
  guard (tail = [.symbol ".",.name "data"])
  return path

/-- Numeric tag for a non-null pointer in the compact two-case encoding. -/
def polarity : Scalar.Tokens → Option (Nat × Scalar.Tokens)
  | .symbol "." :: .name "data" :: .symbol "==" :: .name "NULL" :: .symbol ")" :: ts => some (0,ts)
  | .symbol "." :: .name "data" :: .symbol "!=" :: .name "NULL" :: .symbol ")" :: ts => some (1,ts)
  | _ => none

end Vive.C.Resources
