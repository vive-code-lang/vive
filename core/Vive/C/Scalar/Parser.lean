-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Tables

/-!
# Reading the actions of an emitted scalar block

The supported forms are integer declarations, assignments, conditional
jumps (including overflow tests) and a final unconditional jump. A
braced body binds its own declarations. Parsing an entire fragment
consumes the complete token sequence.
-/

namespace Vive.C.Scalar.Parser

private def declarations (scope : Scope) (types : List CType) : Tokens → Option (Scope × List CType × Tokens)
  | .name name :: .name id :: .symbol ";" :: rest => do
    let some ty := CType.parse? name | return (scope,types,.name name :: .name id :: .symbol ";" :: rest)
    guard (Lexer.identifier id && !scope.contains id)
    declarations {scope with names := id :: scope.names} (ty :: types) rest
  | ts => some (scope,types,ts)

/-- An initialized const declaration binds each declarator before
    reading its initializer. Later declarators can refer to earlier
    values. Appending the local preserves all earlier references. -/
private def declarators (ty : CType) (scope : Scope) (types : List CType) :
    Nat → Tokens → Option (Scope × List CType × List Action × Tokens)
  | n+1, .name id :: .symbol "=" :: ts => do
    guard (Lexer.identifier id && !scope.contains id)
    let i := types.length
    let types := types ++ [ty]
    let scope := { scope with names := scope.names ++ [id] }
    let (rhs,ts) ← expression scope ts
    let action := Action.initializeConst i rhs
    match ts with
    | .symbol ";" :: rest => return (scope,types,[action],rest)
    | .symbol "," :: rest =>
      let (scope,types,more,rest) ← declarators ty scope types n rest
      return (scope,types,action :: more,rest)
    | _ => none
  | _, _ => none

/-- The immutable aggregate is represented by its entire 128-bit value.
    Subsequent field projections extract their bits from this snapshot. -/
private def productLocal (scope : Scope) (types : List CType) (ts : Tokens) :
    Option (Scope × List CType × List Action × Tokens) := do
  let .name id :: .symbol "=" :: .name "vv_word_product" :: .symbol "(" :: rest := ts | none
  guard (Lexer.identifier id && !scope.contains id)
  let scope := {scope with names := scope.names ++ [id], product := some id}
  let (x,.symbol "," :: tail) ← expression scope rest | none
  let (y,.symbol ")" :: .symbol ";" :: ts) ← expression scope tail | none
  return (scope,types ++ [.uwide],[.initializeConst types.length (WordProduct.full x y)],ts)

private def constants (scope : Scope) (types : List CType) :
    Tokens → Option (Scope × List CType × List Action × Tokens)
  | .name "const" :: .name "vv_product_words" :: ts => productLocal scope types ts
  | .name "const" :: .name t :: ts => do
    declarators (← CType.parse? t) scope types ts.length ts
  | ts => some (scope,types,[],ts)

private def builtin? : String → Option Builtin
  | "__builtin_add_overflow" => some .add
  | "__builtin_sub_overflow" => some .sub
  | "__builtin_mul_overflow" => some .mul
  | _ => none

def jump : Tokens → Option (String × Tokens)
  | .name "goto" :: .name label :: .symbol ";" :: rest => do
    guard (Lexer.identifier label)
    return (label,rest)
  | _ => none

private def branch (scope : Scope) (ts : Tokens) : Option (Action × Tokens) := do
  if let .name name :: .symbol "(" :: rest := ts then
    if let some op := builtin? name then
      let (x,.symbol "," :: rest) ← expression scope rest | none
      let (y,.symbol "," :: .symbol "&" :: rest) ← expression scope rest | none
      let (dst,.symbol ")" :: .symbol ")" :: rest) ← object scope rest | none
      let (label,rest) ← jump rest
      return (.overflow op x y dst label,rest)
  let (test,.symbol ")" :: rest) ← expression scope ts | none
  let (label,rest) ← jump rest
  return (.branch test label,rest)

private def action (scope : Scope) : Tokens → Option (Action × Tokens)
  | .name "if" :: .symbol "(" :: ts => branch scope ts
  | ts => do
    let (dst,.symbol "=" :: rest) ← object scope ts | none
    let (rhs,.symbol ";" :: rest) ← expression scope rest | none
    return (.assign dst rhs,rest)

private def actions (scope : Scope) : Nat → Tokens → List Action × Tokens
  | 0,ts => ([],ts)
  | n+1,ts =>
    match action scope ts with
    | none => ([],ts)
    | some (s,rest) =>
      let (body,rest) := actions scope n rest
      (s :: body,rest)

def fragment : Tokens → Option (Fragment × Tokens)
  | .symbol "{" :: ts => do
    let (scope,ts) ← staticTable ts
    let (scope,types,rest) ← declarations scope [] ts
    let (scope,types,inits,rest) ← constants scope types rest
    let (body,rest) := actions scope rest.length rest
    let body := inits ++ body
    if let .symbol "}" :: tail := rest then
      let (label,rest) ← jump tail
      return (⟨types,body,label⟩,rest)
    let (label,.symbol "}" :: rest) ← jump rest | none
    return (⟨types,body,label⟩,rest)
  | ts => do
    let (body,rest) := actions {} ts.length ts
    let (label,rest) ← jump rest
    return (⟨[],body,label⟩,rest)

def parseFragment (text : String) : Option Fragment := do
  let (f,[]) ← fragment (← Lexer.tokenize text) | none
  return f

end Vive.C.Scalar.Parser

namespace Vive.C.Scalar

def execText (text : String) (addr : Address) (store : Store) : Option Exit := do
  (← Parser.parseFragment text).exec addr store

end Vive.C.Scalar
