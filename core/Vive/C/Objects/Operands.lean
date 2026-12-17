-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Syntax
import Vive.C.Reader

namespace Vive.C.Objects
namespace Parser
open Scalar (Tokens Expr Place)

open Read

abbrev operand := Scalar.Parser.operand {}
abbrev exterior := Read.load

def field (name : String) : Read Place := do
  let .field p key ← exterior | failure
  guard (key == name)
  return p

private def suffix (x : Path) : Read Path
  | .symbol "[" :: .number 0 :: .symbol "]" :: ts => do
    let .member p "data" := x | none
    suffix (.first p) ts
  | .symbol "[" :: .name i :: .symbol "]" :: ts => do
    let .member p "data" := x | none
    suffix (.index p i) ts
  | .symbol "." :: .name id :: ts => suffix (.member x id) ts
  | ts => some (x,ts)

def path : Read Path := do suffix (.ofPlace (← exterior))

private def addressOf : Read Path := do
  skip "&"
  unless ← accept "(" do return ← path
  let p ← path
  skip ")"
  return p

private def delta : Read (List Delta)
  | .symbol "+" :: .number off :: ts => do
    guard (off < 2^63)
    let (rest,ts) ← delta ts
    return (.offset off :: rest,ts)
  | .symbol "+" :: .name i :: .symbol "*" :: .number stride :: ts => do
    guard (stride < 2^63)
    let (rest,ts) ← delta ts
    return (.stride i stride :: rest,ts)
  | ts => some ([],ts)

def location : Read Location := do
  let p ← field "data"
  let idx ← after "+" operand
  let ty ← after "* sizeof(" named
  return ⟨⟨p,idx⟩,ty,← after ")" delta⟩

def move : Read Move := do
  skip "memcpy("
  let loading := (← get) matches .symbol "&" :: _
  let (member,loc) ← if loading then do
      pure (← addressOf,← after "," location)
    else do
      let loc ← location
      pure (← after "," addressOf,loc)
  let width ← after ", sizeof(" path
  skip "));"
  return ⟨loading,loc,member,width⟩

/-- Read an unsigned constant or the expression used for a negative
    bound. The latter is well-defined for the minimum signed word. -/
def limit : Read Int := do
  if ← accept "UINT64_C(" then
    let n ← number
    guard (n < 2^64)
    skip ")"
    return Int.ofNat n
  let n ← after "(-INT64_C(" number
  guard (n < 2^63)
  skip ") - 1)"
  return -(Int.ofNat n)-1

def comparison : Read Predicate := do
  if ← accept "*(const unsigned char *)" then
    let p ← addressOf
    skip "> 1"
    return ⟨p,.flag⟩
  let p ← after "(" path
  skip ")"
  let lower ← accept "<"
  unless lower do skip ">"
  let some (.fixed rep) := Scalar.CType.parse? (← after "((" named) | failure
  let bound ← after ")(" limit
  skip "))"
  guard ((Core.IntDomain.full rep).contains bound)
  return ⟨p,if lower then .minimum rep bound else .maximum rep bound⟩

def predicate : Read Predicate := do
  let p ← after "if (" comparison
  skip ") valid = false;"
  return p

end Parser

end Vive.C.Objects
