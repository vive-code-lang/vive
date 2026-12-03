-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Pieces

/-!
Small closed C templates used by activation and launch adapters.
-/
namespace Vive.C.Service.Body.Parser

open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)

private def prefixTokens : Tokens → Tokens → Option Tokens
  | [],ts => some ts
  | tok::more,seen::tail => if tok == seen then prefixTokens more tail else none
  | _,[] => none

def consume (text : String) (ts : Tokens) : Option Tokens := do
  prefixTokens (← Scalar.Lexer.tokenize text) ts

def optionalText (text : String) (ts : Tokens) : Bool × Tokens :=
  match consume text ts with | some rest => (true,rest) | none => (false,ts)

def linkage (ts : Tokens) : Option Tokens :=
  consume "static inline" ts <|> consume "static __attribute__((cold, noinline))" ts <|>
    consume "static __attribute__((noinline))" ts

def reservedName? (name : String) : Option String :=
  if name.endsWith "_reserved" then some (name.dropRight "_reserved".length) else none

end Vive.C.Service.Body.Parser
