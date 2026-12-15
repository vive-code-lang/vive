-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Function
import Vive.C.Scalar.Parser

/-! Read the arguments of a direct worker call and its return edges. -/
namespace Vive.C.Scalar.Parser

def actual (ts : Tokens) : Option (Actual × Tokens) := do
  let (pointer,rest) := match ts with
    | .symbol "&" :: rest => (true,rest)
    | ts => (false,ts)
  let (.outer p,tail) ← object {} rest | none
  return (⟨p,pointer⟩,tail)

/-- Address of a scalar compound literal initialized by a variable
    load. The separate temporary has the indicated scalar carrier. -/
def scalarTemporary (ts : Tokens) : Option (CType × Place × Tokens) := do
  let .name "vv_arg_address" :: .symbol "(" :: .name "VV_LITERAL" :: .symbol "(" :: .name ty :: .symbol ")" :: .symbol "{" :: ts := ts | none
  let carrier ← CType.parse? ty
  let (.load (.outer p), .symbol "}" :: .symbol ")" :: tail) ← operand {} ts | none
  return (carrier,p,tail)

def callHeadWith {α : Type} (read : TokenReader α) : Tokens → Option (String × List α × Tokens)
  | .name symbol :: .symbol "(" :: ts => do
    guard (Lexer.identifier symbol)
    let (args,rest) ← TokenReader.arguments read ts
    return (symbol,args,rest)
  | _ => none

def invocationWith {α : Type} (read : TokenReader α) : Tokens → Option (Invocation α × Tokens)
  | .name "if" :: .symbol "(" :: ts => do
    let (sym,args,.symbol ")" :: rest) ← callHeadWith read ts | none
    let (yes,rest) ← jump rest
    let (no,rest) ← jump rest
    return (⟨sym,args,yes,no⟩,rest)
  | ts => do
    let (sym,args,.symbol ";" :: rest) ← callHeadWith read ts | none
    let (label,rest) ← jump rest
    return (⟨sym,args,label,label⟩,rest)

/-- Read all three destinations of a signed worker reply. Both tests
    must use the result of the same call. Zero takes the last jump. -/
def signedJumps (status : String) (ts : Tokens) : Option (String × String × String × Tokens) := do
  let (yes,ts) ← test ">" ts
  let (fault,ts) ← test "<" ts
  let (no,ts) ← jump ts
  return (yes,no,fault,ts)
where
  test (op : String) : Tokens → Option (String × Tokens)
    | .name "if" :: .symbol "(" :: .name id :: .symbol cmp :: .number 0 :: .symbol ")" :: ts =>
      if id == status && cmp == op then jump ts else none
    | _ => none

/-- A local signed status has three edges. Its declaration must not
    hide the called symbol or any of the caller's operands. -/
def signedInvocationWith {α : Type} (read : TokenReader α) (reserved : String → Bool)
    (ts : Tokens) : Option (Invocation α × String × Tokens) := do
  let .symbol "{" :: .name "int" :: .name status :: .symbol "=" :: ts := ts | none
  let (name,args,.symbol ";" :: ts) ← callHeadWith read ts | none
  guard (Lexer.identifier status && status != name && !reserved status)
  let (yes,no,bad,.symbol "}" :: tail) ← signedJumps status ts | none
  return (⟨name,args,yes,no⟩,bad,tail)

def callHead := callHeadWith actual
def invocation := invocationWith actual

end Vive.C.Scalar.Parser
