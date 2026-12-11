-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Expressions
import Vive.C.Scalar.Function

/-! Scalar declarations with initializers, and updates of a plain
    identifier. Each compound addition reads its lvalue once and
    converts the result back to the declared type. -/
namespace Vive.C.Scalar.Parser

def initializers (scope : Scope) : Nat → Tokens → Option (List (Variable × Expr) × Tokens)
  | n+1,.name "uint64_t" :: .name key :: .symbol "=" :: ts => do
    guard (Lexer.identifier key)
    let (e,.symbol ";" :: rest) ← expression scope ts | none
    let (entries,tail) ← initializers scope n rest
    return ((⟨.u64,key,false⟩,e)::entries,tail)
  | _,ts => some ([],ts)

def assignments (items : List (Variable × Expr)) := items.map fun (v,e) => Action.assign (.outer v.place) e

def increments (scope : Scope) : Nat → Tokens → Option (List Action × Tokens)
  | n+1,.name key :: .symbol "+=" :: ts => do
    guard (Lexer.identifier key)
    let (rhs,.symbol ";" :: rest) ← expression scope ts | none
    let (body,tail) ← increments scope n rest
    let cell := Object.outer (.name key)
    return (.assign cell (.binary .add (.load cell) rhs) :: body,tail)
  | _,ts => some ([],ts)

end Vive.C.Scalar.Parser
