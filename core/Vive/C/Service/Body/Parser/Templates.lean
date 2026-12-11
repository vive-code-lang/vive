-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Tokens
import Vive.C.Service.Body.Parser.Pieces
import Vive.C.Service.Body.Parser.Types

/-!
Small closed C templates used by activation and launch adapters.
-/
namespace Vive.C.Service.Body.Parser

open Scalar (Tokens)
export Scalar.Header (consume)

def optionalText (text : String) (ts : Tokens) : Bool × Tokens :=
  match consume text ts with | some rest => (true,rest) | none => (false,ts)

def linkage (ts : Tokens) : Option Tokens :=
  consume "static inline" ts <|> consume "static __attribute__((cold, noinline))" ts <|>
    consume "static __attribute__((noinline))" ts

def reservedName? (name : String) : Option String :=
  if name.endsWith "_reserved" then some (name.dropRight "_reserved".length) else none

end Vive.C.Service.Body.Parser
