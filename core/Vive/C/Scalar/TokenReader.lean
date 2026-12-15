-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Fuel
import Vive.C.Scalar.Lexer

namespace Vive.C.Scalar

/-- A successful read returns a value and the unconsumed token suffix. -/
abbrev TokenReader := StateT Tokens Option

namespace TokenReader

/-- Stop at the first token sequence that does not match. -/
def collect (read : TokenReader α) : Fuel → Tokens → List α × Tokens :=
  go []
where
  go (items : List α) : Fuel → Tokens → List α × Tokens
    | .done,ts => (items.reverse,ts)
    | .more next,ts =>
      match read ts with
      | none => (items.reverse,ts)
      | some (item,rest) => go (item::items) (next ()) rest

/-- One successful read prepends its result to the ordered remainder.
    A mismatch leaves the suffix intact. -/
theorem collect_more (read : TokenReader α) (next : Unit → Fuel) (ts : Tokens) :
    collect read (.more next) ts =
      match read ts with
      | none => ([],ts)
      | some (a,rest) =>
        let (xs,tail) := collect read (next ()) rest
        (a::xs,tail) := by
  have push (a : α) (fuel : Fuel) (items : List α) (ts : Tokens) :
      collect.go read (items ++ [a]) fuel ts =
        let (xs,tail) := collect.go read items fuel ts
        (a::xs,tail) := by
    induction fuel generalizing items ts with
    | done => simp [collect.go]
    | more f ih =>
      simp only [collect.go]
      split
      · simp
      · rw [← List.cons_append]; exact ih () _ _
  simp only [collect,collect.go]
  split
  · rfl
  · exact push _ (next ()) [] _

def many (read : TokenReader α) (ts : Tokens) := collect read (.length ts) ts

/-- Read the last two arguments of a call through its closing parenthesis. -/
def argumentPair (read : TokenReader α) : TokenReader (α × α) := fun ts => do
  let (x,.symbol "," :: ts) ← read ts | none
  let (y,.symbol ")" :: rest) ← read ts | none
  return ((x,y),rest)

/-- Distinguish a closing delimiter from a comma and reject any other separator. -/
@[inline] def endsList (close sep : String) : Option Bool :=
  if sep == close then some true else if sep == "," then some false else none

/-- Read a nonempty comma-separated list through its closing delimiter.
    Spend one token of the original input per item so the interpreter can loop directly. -/
def commaList (close : String) (read : TokenReader α) : TokenReader (List α) := fun ts =>
  go ts [] ts
where
  go : Tokens → List α → TokenReader (List α)
    | [], _, _ => none
    | _ :: fuel, rev, ts => do
      let (x,.symbol sep :: rest) ← read ts | none
      let rev := x :: rev
      if ← endsList close sep then return (rev.reverse,rest)
      go fuel rev rest

abbrev parameters (read : TokenReader α) := commaList ")" read

/-- Prototypes and definitions spell an empty parameter list `void`. -/
def formals (read : TokenReader α) : TokenReader (List α)
  | .name "void" :: .symbol ")" :: rest => some ([],rest)
  | ts => parameters read ts

/-- Calls can have an empty argument list. -/
def arguments (read : TokenReader α) : TokenReader (List α)
  | .symbol ")" :: rest => some ([],rest)
  | ts => parameters read ts

end TokenReader
end Vive.C.Scalar
