-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header

/-! Select the complete function and check its declaration before
passing the body tokens to the corresponding statement reader. -/
namespace Vive.C.Scalar.Header

def consume (text : String) (tokens : Tokens) : Option Tokens := do
  let shape ← Lexer.tokenize text
  guard (tokens.take shape.length == shape)
  return tokens.drop shape.length

def complete (text : String) (tokens : Tokens) : Option Unit := do
  let tail ← consume text tokens
  guard tail.isEmpty

def functionTokens (header name params : String) (returnType := "bool")
    (profile : String → Option Bool := fun _ => none) : Option Tokens := do
  let text ← source profile header name returnType
  let ts ← Lexer.tokenize text
  consume ("static inline " ++ returnType ++ " " ++ name ++ "(" ++ params ++ ") {") ts

end Vive.C.Scalar.Header
